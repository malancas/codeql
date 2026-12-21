---
category: minorAnalysis
---
* The `actions/missing-provenance-attestation` query now recognizes `docker` commands run with `sudo`, `docker buildx build` and `docker/build-push-action` outputs that export to a registry, and `docker/build-push-action` steps that push to both a local and a remote registry.
