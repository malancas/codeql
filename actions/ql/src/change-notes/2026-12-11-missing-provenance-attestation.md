---
category: newQuery
---
* Added a new query, `actions/missing-provenance-attestation`, to detect workflows that publish container images or release assets without a recognized GitHub artifact attestation for build provenance, or npm packages without npm provenance. The query is opt-in: it reports nothing unless the `codeql/require-provenance-attestation` model pack, or another data extension for the `provenanceRequiredDataModel` extensible predicate, lists the artifact types that must have provenance.
