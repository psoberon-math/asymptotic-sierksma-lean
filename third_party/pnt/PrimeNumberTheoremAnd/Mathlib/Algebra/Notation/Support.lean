/-
Derived from AlexKontorovich/PrimeNumberTheoremAnd, commit 2e6b8d28eafa94b4ef12bcc8e96283be74492dc7.
Upstream source: PrimeNumberTheoremAnd/Mathlib/Algebra/Notation/Support.lean
Modified for the pinned Lean 4.35.0-rc2 certificate: blueprint metadata removed;
see source-manifest.json and extract.py for the exact compatibility changes.
Original attribution notices are preserved. License: Apache-2.0 (LICENSE.upstream).
-/
module

public import Mathlib.Algebra.Notation.Support


public section

namespace Function

variable {α : Type*} [Zero α]

theorem support_id : support (id : α → α) = {0}ᶜ := by
  ext; simp

theorem support_id' {α : Type*} [Zero α] : support (fun x : α ↦ x) = {0}ᶜ :=
  support_id

end Function
