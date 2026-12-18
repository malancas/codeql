/**
 * Provides classes and predicates for finding published artifacts without a recognized
 * provenance attestation.
 */

import actions
private import codeql.actions.config.Config as Config

// Artifact types
/**
 * Holds if published artifacts of type `artifactType` must have provenance. Artifact types are
 * opted in with the `provenanceRequiredDataModel` extensible predicate.
 */
private predicate requiresProvenance(string artifactType) {
  Config::provenanceRequiredDataModel(artifactType)
}

/** Gets a description of artifacts of type `artifactType`, such as `a container image`. */
string getArtifactTypeDescription(string artifactType) {
  artifactType = "container" and result = "a container image"
  or
  artifactType = "release" and result = "release assets"
  or
  artifactType = "npm" and result = "an npm package"
}

/** Gets a description of the provenance required for artifacts of type `artifactType`. */
string getRequiredProvenanceDescription(string artifactType) {
  artifactType = ["container", "release"] and
  result = "GitHub artifact attestation for build provenance"
  or
  artifactType = "npm" and result = "npm provenance"
}

// Attestation steps
/** Holds if `step` supplies a nonempty value for `input`. */
private predicate hasAttestationInput(UsesStep step, string input) {
  step.getArgument(input).trim() != ""
}

/** Holds if `step` supplies an explicit SLSA v1 provenance predicate. */
private predicate hasSlsaProvenancePredicate(UsesStep step) {
  step.getArgument("predicate-type").trim() = "https://slsa.dev/provenance/v1" and
  hasAttestationInput(step, ["predicate", "predicate-path"]) and
  not (hasAttestationInput(step, "predicate") and hasAttestationInput(step, "predicate-path"))
}

/** Holds if `step` requests build provenance from a supported GitHub attestation action. */
private predicate isAttestationStep(UsesStep step) {
  exists(string action |
    action = step.getCallee().toLowerCase() and
    action in ["actions/attest", "actions/attest-build-provenance"] and
    // Before v4 only the wrapper generated provenance automatically, and it ignored mode inputs.
    if step.getMajorVersion() < 4
    then action = "actions/attest-build-provenance" or hasSlsaProvenancePredicate(step)
    else (
      not (action = "actions/attest" and hasAttestationInput(step, "sbom-path")) and
      (
        not hasAttestationInput(step, ["predicate-type", "predicate", "predicate-path"]) or
        hasSlsaProvenancePredicate(step)
      )
    )
  )
}

// OIDC permissions
/** Holds if `permissions` does not rule out `id-token: write`. */
private predicate mayGrantIdTokenWrite(Permissions permissions) {
  not permissions.getPermission("id-token") = ["read", "none"] and
  exists(permissions.getPermission("id-token"))
}

/** The OIDC permission a workflow can inherit for this invocation. */
private newtype TInvocationOidc =
  Standalone() or
  CalledWithOidc() or
  CalledWithoutOidc()

/** Holds if `job` may receive `id-token: write` in the invocation with `oidc`. */
private predicate mayReceiveIdTokenWrite(Job job, TInvocationOidc oidc) {
  oidc != CalledWithoutOidc() and
  (
    mayGrantIdTokenWrite(job.getPermissions())
    or
    not exists(job.getPermissions()) and
    (
      mayGrantIdTokenWrite(job.getEnclosingWorkflow().getPermissions())
      or
      not exists(job.getEnclosingWorkflow().getPermissions()) and oidc = CalledWithOidc()
    )
  )
}

/** Gets the OIDC permission passed by `call` from a workflow invoked with `oidc`. */
private TInvocationOidc getCalleeOidc(ExternalJob call, TInvocationOidc oidc) {
  if mayReceiveIdTokenWrite(call, oidc)
  then result = CalledWithOidc()
  else result = CalledWithoutOidc()
}

// Publishers
/** Holds if `text` contains an image or URL on a registry on the runner, such as `localhost:5000/app`. */
bindingset[text]
private predicate mentionsLocalRegistry(string text) {
  text.regexpMatch("(?is)(?:.*[\\s,=\"'/])?(?:localhost|127\\.0\\.0\\.1)[:/].*")
}

/**
 * Holds if `command` in `step` pushes an image with `docker push` or `docker image push`.
 * Pushes to a registry on the runner are ignored.
 */
private predicate isDockerPushCommand(Run step, string command) {
  command = step.getScript().getACommand() and
  command.regexpMatch("(?i)^\\s*docker\\s+(?:image\\s+)?push\\b.*") and
  not mentionsLocalRegistry(command)
}

/**
 * Holds if `command` in `step` builds and pushes an image with `docker buildx build --push`.
 * Pushes to a registry on the runner are ignored.
 */
private predicate isBuildxPushCommand(Run step, string command) {
  command = step.getScript().getACommand() and
  command.regexpMatch("(?i)^\\s*docker\\s+buildx\\s+build\\b.*\\s--push(?:=true)?(?:\\s|$).*") and
  not mentionsLocalRegistry(command)
}

/**
 * Holds if `step` uses `docker/build-push-action` to push an image, because `push` is set to a
 * value other than literal `false` or `outputs` sets `push=true`. Pushes to a registry on the
 * runner are ignored.
 */
private predicate isBuildPushActionPush(UsesStep step) {
  step.getCallee().toLowerCase() = "docker/build-push-action" and
  (
    exists(string push | push = step.getArgument("push").trim().toLowerCase() |
      not push = ["", "false"]
    )
    or
    step.getArgument("outputs").regexpMatch("(?is).*\\bpush\\s*=\\s*true\\b.*")
  ) and
  not mentionsLocalRegistry(step.getArgument(["tags", "outputs"]))
}

// Command lines
/** Holds if `command` is an inline publisher command line or GoReleaser `args`. */
private predicate isPublisherCommandLine(string command) {
  exists(Run step | command = step.getScript().getACommand() |
    command.regexpMatch("(?i)^\\s*(?:npm|pnpm|gh\\s+release\\s+create)\\s.*")
  )
  or
  exists(UsesStep step |
    step.getCallee().toLowerCase() = "goreleaser/goreleaser-action" and
    command = step.getArgument("args")
  )
}

/**
 * Gets `command` with quotes removed from quoted single words, other quoted text replaced by `""`,
 * and any shell comment or arguments after a standalone `--` removed.
 *
 * Each regex consumes runs of characters, rather than one character per repetition, so
 * long quoted words do not exhaust the regex engine's stack.
 */
private string getNormalizedCommandLine(string command) {
  isPublisherCommandLine(command) and
  result =
    command
        .regexpReplaceAll("\"([^\"\\\\\\s]*+)\"", "$1")
        .regexpReplaceAll("'([^'\\s]*+)'", "$1")
        .regexpReplaceAll("\"[^\"\\\\]*+(?:\\\\.[^\"\\\\]*+)*+\"|'[^']*+'", "\"\"")
        .regexpReplaceAll("(?s)\\s(?:#|--(?:\\s|$)).*", "")
}

// Release publishers
/** Holds if the GoReleaser arguments `args` skip publishing. */
private predicate skipsGoReleaserPublish(string args) {
  exists(string text | text = getNormalizedCommandLine(args) |
    text.regexpMatch("(?is).*\\s--skip(?:=|\\s++)(?:[a-z0-9-]+,)*publish(?:,\\S*+)?(?:\\s.*)?")
    or
    // The last legacy `--skip-publish` option wins.
    text.regexpCapture("(?s).*\\s(--skip-publish(?:=\\S*+)?)(?:\\s.*)?", 1)
        .regexpMatch("--skip-publish(?:=(?:[1tT]|true|True|TRUE))?")
  )
}

/**
 * Holds if `args` runs the GoReleaser `release` command without skipping publishing. Snapshot,
 * `--prepare` and `--split` builds don't publish.
 */
private predicate isGoReleaserPublishArgs(string args) {
  exists(string text | text = getNormalizedCommandLine(args) |
    text.regexpMatch("(?is)\\s*release(?:\\s.*)?") and
    not text.regexpMatch("(?is).*\\s--(?:snapshot|prepare|split)(?:=true)?(?:\\s.*)?")
  ) and
  not skipsGoReleaserPublish(args)
}

/** Holds if `step` uses an action that uploads release assets. */
private predicate isReleaseActionUpload(UsesStep step) {
  exists(string action | action = step.getCallee().toLowerCase() |
    action = "softprops/action-gh-release" and exists(step.getArgument("files"))
    or
    action = "ncipollo/release-action" and exists(step.getArgument("artifacts"))
    or
    action = "goreleaser/goreleaser-action" and isGoReleaserPublishArgs(step.getArgument("args"))
  )
}

/**
 * Holds if `gh release create` is passed an asset that looks like a file, such as
 * `dist/app.tar.gz`, a glob or an archive or checksum file. The tag and any word after an option
 * are ignored, because the option may take that word as its value.
 */
private predicate hasGhReleaseCreateAsset(string command) {
  exists(string assets |
    assets =
      getNormalizedCommandLine(command)
          // Keep escaped whitespace within words and ignore redirection targets.
          .regexpReplaceAll("\\\\[ \\t]", "")
          .regexpReplaceAll("(?:\\s+(?:[0-9]+)?|(?<=\\S))(?:>>?|<<?)\\s*\\S++", " ")
          .regexpReplaceAll("\\s-[^\\s=]*+(?:=\\S*+|\\s++(?!-)\\S++)?", " ")
          .regexpCapture("(?is)\\s*gh\\s+release\\s+create\\s++\\S++(.*)", 1) and
    assets
        .regexpFind("\\S++", _, _)
        .regexpMatch("(?i)[^-$].*(?:[/*].*|\\.(?:zip|t?gz|tar|xz|bz2|zst|7z|deb|rpm|apk|dmg|pkg|msi|exe|jar|whl|appimage|sha256|sig|pem)|SUMS)")
  )
}

/** Holds if `command` in `step` uploads assets to a GitHub release. */
private predicate isGhReleaseAssetCommand(Run step, string command) {
  command = step.getScript().getACommand() and
  (
    command.regexpMatch("(?i)^\\s*gh\\s+release\\s+upload\\b.*")
    or
    hasGhReleaseCreateAsset(command)
  )
}

// npm publishers
/** Gets the value of `env:` variable `name`, ignoring case, in `env`. */
bindingset[name]
private string getEnvValue(Env env, string name) {
  exists(string key |
    result = env.getEnvVarValue(key).getValue().trim() and
    key.toLowerCase() = name.toLowerCase()
  )
}

/**
 * Gets the value of `env:` variable `name`, ignoring case, for `step`, from the innermost of the
 * step, job and workflow `env:` blocks that defines it.
 */
bindingset[name]
private string getInScopeEnvValue(Step step, string name) {
  result = getEnvValue(step.getEnv(), name)
  or
  not exists(getEnvValue(step.getEnv(), name)) and
  (
    result = getEnvValue(step.getEnclosingJob().getEnv(), name)
    or
    not exists(getEnvValue(step.getEnclosingJob().getEnv(), name)) and
    result = getEnvValue(step.getEnclosingWorkflow().getEnv(), name)
  )
}

/** Holds if `command` explicitly disables npm provenance. */
private predicate disablesNpmProvenance(string command) {
  getNormalizedCommandLine(command)
      .regexpMatch("(?s).*\\s(?:--provenance=false|--no-provenance)(?:\\s.*)?")
}

/** Holds if `command` enables npm provenance without an explicit disabling flag. */
private predicate enablesNpmProvenance(string command) {
  getNormalizedCommandLine(command).regexpMatch("(?s).*\\s--provenance(?:=true)?(?:\\s.*)?") and
  not disablesNpmProvenance(command)
}

/** Holds if the last dry-run option in `command` enables dry-run mode. */
private predicate enablesNpmDryRun(string command) {
  getNormalizedCommandLine(command)
      .regexpCapture("(?s).*\\s(--(?:no-)?dry-run(?:=\\S*+)?(?:\\s++(?:true|false)(?=\\s|$))?).*", 1)
      .regexpMatch("--dry-run(?:=true|\\s++true)?")
}

/** Holds if `command` in `step` runs `npm publish` or `pnpm publish` without enabling dry-run mode. */
private predicate isNpmPublishCommand(Run step, string command) {
  command = step.getScript().getACommand() and
  getNormalizedCommandLine(command).regexpMatch("(?is)\\s*p?npm\\s++publish(?:\\s.*)?") and
  not enablesNpmDryRun(command)
}

/** Holds if `step` enables npm provenance through `NPM_CONFIG_PROVENANCE` or `npm config set`. */
private predicate enablesNpmProvenanceInStep(Run step) {
  exists(string value |
    value = getInScopeEnvValue(step, "NPM_CONFIG_PROVENANCE").toLowerCase() and
    not value = ["", "false", "0"]
  )
  or
  step.getScript()
      .getRawScript()
      .regexpMatch("(?is).*(?:\\bnpm_config_provenance=[\"']?(?:true|1)|\\bnpm\\s+config\\s+set\\s+provenance(?:=|\\s+)[\"']?true)\\b.*")
}

/** Holds if `registry` is on the runner or is GitHub Packages. Neither accepts npm provenance. */
bindingset[registry]
private predicate isNpmRegistryWithoutProvenance(string registry) {
  registry
      .regexpMatch("(?i)[\"']?(?:https?://)?(?:localhost|127\\.0\\.0\\.1|npm\\.pkg\\.github\\.com)(?:[:/].*)?")
}

/** Gets the `--registry` value passed on the npm command line `command`, if any. */
private string getNpmCommandLineRegistry(string command) {
  result =
    getNormalizedCommandLine(command).regexpCapture("(?is).*\\s--registry(?:=|\\s++)(\\S++).*", 1)
}

/**
 * Holds if `command` in `step` publishes to a registry that doesn't accept npm provenance. A
 * `--registry` option overrides `NPM_CONFIG_REGISTRY`.
 */
private predicate publishesToNpmRegistryWithoutProvenance(Run step, string command) {
  isNpmPublishCommand(step, command) and
  (
    isNpmRegistryWithoutProvenance(getNpmCommandLineRegistry(command))
    or
    not exists(getNpmCommandLineRegistry(command)) and
    isNpmRegistryWithoutProvenance(getInScopeEnvValue(step, "NPM_CONFIG_REGISTRY"))
  )
}

/** Holds if the source repository is known to be private or internal. */
private predicate isNonPublicRepository() {
  exists(string visibility | Config::repositoryDataModel(visibility, _) |
    visibility.toLowerCase() = ["private", "internal"]
  )
}

/**
 * Holds if `command` in `step` publishes an npm package without npm provenance in the invocation
 * with `oidc`. npm provenance is only available for public source repositories and registries
 * that accept it. Trusted publishing generates provenance automatically when the job can request
 * an OIDC token.
 */
private predicate isNpmPublishWithoutProvenance(Run step, string command, TInvocationOidc oidc) {
  isNpmPublishCommand(step, command) and
  not enablesNpmProvenance(command) and
  not (enablesNpmProvenanceInStep(step) and not disablesNpmProvenance(command)) and
  not publishesToNpmRegistryWithoutProvenance(step, command) and
  not isNonPublicRepository() and
  not (
    mayReceiveIdTokenWrite(step.getEnclosingJob(), oidc) and
    not disablesNpmProvenance(command)
  )
}

/** Gets the type of an artifact published by `step`. */
private string getAPublishedArtifactType(Step step) {
  (
    isDockerPushCommand(step, _) or
    isBuildxPushCommand(step, _) or
    isBuildPushActionPush(step)
  ) and
  result = "container"
  or
  (
    isReleaseActionUpload(step) or
    isGhReleaseAssetCommand(step, _)
  ) and
  result = "release"
  or
  isNpmPublishCommand(step, _) and result = "npm"
}

// Workflow traversal
/** Gets a local reusable-workflow call to `callee`, if any. */
private ExternalJob getALocalCall(Workflow callee) {
  result = callee.(ReusableWorkflow).getACaller() and
  result.getCalleeNode().getValue().startsWith("./")
}

/** Holds if local composite action `action`, or one it calls, has an attestation step. */
private predicate compositeActionHasAttestation(CompositeAction action) {
  exists(UsesStep step |
    step.getEnclosingCompositeAction() = action and
    isAttestationStep(step)
  )
  or
  exists(CompositeAction inner |
    inner.getACallerStep().getEnclosingCompositeAction() = action and
    compositeActionHasAttestation(inner)
  )
}

/**
 * Holds if `workflow` can be triggered by `workflow_run` when `publisher` completes, so it can
 * attest artifacts that `publisher` produced.
 */
private predicate isFollowUpWorkflowOf(Workflow workflow, Workflow publisher) {
  exists(Event event |
    event = workflow.getOn().getAnEvent() and
    event.getName() = "workflow_run" and
    event.getAPropertyValue("workflows") = publisher.getName() and
    (
      not event.hasProperty("types")
      or
      event.getAnActivityType() = "completed"
    )
  )
}

/**
 * Holds if `workflow`, invoked with `oidc`, may create a GitHub build provenance attestation.
 * This includes attestation steps in the workflow, in local composite actions it calls, in local
 * reusable workflows it calls and in `workflow_run` follow-up workflows, and external or
 * unresolved reusable-workflow calls that may receive `id-token: write`.
 */
private predicate workflowMayAttest(Workflow workflow, TInvocationOidc oidc) {
  (
    exists(UsesStep attest |
      attest.getEnclosingWorkflow() = workflow and
      not exists(attest.getEnclosingCompositeAction()) and
      isAttestationStep(attest)
    )
    or
    exists(CompositeAction action |
      action.getACallerStep().getEnclosingWorkflow() = workflow and
      compositeActionHasAttestation(action)
    )
    or
    exists(Workflow followUp |
      isFollowUpWorkflowOf(followUp, workflow) and
      workflowMayAttest(followUp, Standalone())
    )
  )
  or
  exists(ExternalJob call | call.getEnclosingWorkflow() = workflow |
    // Attestations require `id-token: write`.
    not call = getALocalCall(_) and
    mayReceiveIdTokenWrite(call, oidc)
    or
    exists(Workflow callee |
      call = getALocalCall(callee) and
      workflowMayAttest(callee, getCalleeOidc(call, oidc))
    )
  )
}

/** Holds if `workflow` can be triggered independently of a reusable-workflow call. */
private predicate hasStandaloneTrigger(Workflow workflow) {
  not workflow instanceof ReusableWorkflow
  or
  exists(Event event |
    event = workflow.getOn().getAnEvent() and
    event.getName() != "workflow_call"
  )
}

/**
 * Holds if `workflow` can run in an invocation with `oidc`, either on its own or along a chain of
 * local reusable-workflow calls.
 */
private predicate hasInvocation(Workflow workflow, TInvocationOidc oidc) {
  oidc = Standalone() and hasStandaloneTrigger(workflow)
  or
  exists(ExternalJob call, TInvocationOidc callerOidc |
    call = getALocalCall(workflow) and
    hasInvocation(call.getEnclosingWorkflow(), callerOidc) and
    oidc = getCalleeOidc(call, callerOidc)
  )
}

/**
 * Holds if `workflow` can run in an invocation with `oidc` that has no attestation in its
 * invocation tree, either on its own or along a chain of local reusable-workflow calls.
 */
private predicate hasUnattestedInvocation(Workflow workflow, TInvocationOidc oidc) {
  not workflowMayAttest(workflow, oidc) and
  (
    oidc = Standalone() and hasStandaloneTrigger(workflow)
    or
    exists(ExternalJob call, TInvocationOidc callerOidc |
      call = getALocalCall(workflow) and
      hasUnattestedInvocation(call.getEnclosingWorkflow(), callerOidc) and
      oidc = getCalleeOidc(call, callerOidc)
    )
  )
}

/** A workflow step that publishes an artifact recognized by this library. */
class PublishStep extends Step {
  PublishStep() {
    not exists(this.getEnclosingCompositeAction()) and
    exists(getAPublishedArtifactType(this))
  }

  /** Gets the type of an artifact published by this step, such as `container`. */
  string getAnArtifactType() { result = getAPublishedArtifactType(this) }

  /**
   * Gets the type of an artifact published by this step that requires provenance, when some
   * invocation of the enclosing workflow has no recognized provenance for it.
   */
  string getAnUnattestedArtifactType() {
    result = this.getAnArtifactType() and
    requiresProvenance(result) and
    (
      result = ["container", "release"] and
      hasUnattestedInvocation(this.getEnclosingWorkflow(), _)
      or
      // Only npm provenance satisfies npm packages, so workflow attestations are not considered.
      result = "npm" and
      exists(TInvocationOidc oidc |
        hasInvocation(this.getEnclosingWorkflow(), oidc) and
        isNpmPublishWithoutProvenance(this, _, oidc)
      )
    )
  }
}
