# Installed CI scope review

The independent reviewer used claude-poli, Opus 5.5, medium effort on the proposal
based on 98f84d28. The [proposal](../specifications/Modular-CI-proposal.md) preserves
the historical contracts. Implementation acceptance is a separate decision.

**Result: FREEZE at `aa9677904d71f1d200874932beee41bfbfc0986f`.** There are no blockers.

**What I checked**
- HEAD is `aa967790`. It is 1 commit after `b591a30e`.
- HEAD still contains base `98f84d28` and #427 (`791bba32`). The working tree is clean.
- The commit changes only 2 files: `specifications/Modular-CI-proposal.md` (lines 118–134) and its line in `evidence/SHA256SUMS`.
- The proposal hash is `824cbaa0…de99`. It is the same as in `evidence/SHA256SUMS`.
- `python3 .github/scripts/check_proposals.py 98f84d28 HEAD` passes. All 5 checker tests pass.
- I made no edits. I used no network. I started no CI.

**The last blocker is fixed**
1. **The 9 files:** I ran `git show 7f2d5382:<path> | sha256sum` for each file. All 9 digests match the list. A digest is a fixed hash of the file content. None of the 9 files is in the base.
2. **The 10th file:** The F9 snapshot adds exactly 10 proposal and amendment files. The list leaves out only `CONTRACTS-FV-EULER-HO-amendment-10-open-ten.md`. The reason in the text is correct. The pattern `is_proposal` in `.github/scripts/check_proposals.py:17` does not match that file name. The file gets no exemption and no closure credit.
3. **The missing name:** The text now names it: `F9 installed composition coverage`. That job exists at `7f2d5382:.github/workflows/f9-samples.yml:662`.

**Principles**
- The change only adds records to the proposal. It adds no new block, no copied code and no solver or criteria change.
- F9 is still blocked. F9 work stays local only. Nothing is in F10 scope.

**What you do now**

You can freeze the proposal at `aa9677904d71f1d200874932beee41bfbfc0986f`. If someone pushes another commit, it needs a new check.
