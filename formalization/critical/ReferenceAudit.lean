import PaperAlignment.All
import Lean

/-! Audit the declarations cited by the revised Part II, including those
outside the dependency tree of Theorem 1.1. Run from formalization/critical.
The path column of References.tsv is relative to the repository root. -/

#check @Critical.Paper.Edition.theorem_1_1
#print Critical.Paper.Edition.Conclusions
#check @Critical.Shape.universality
#check @Critical.Shape.raw_joint
#check @Critical.Shape.different_u_orders
#check @Critical.Twin.recovery

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let lines ← IO.FS.lines "References.tsv"
  let mut names : NameSet := {}
  let mut refs : Array Name := #[]
  let (_, s) := ((CollectAxioms.collect ``Critical.Paper.Edition.theorem_1_1).run env).run {}
  logInfo m!"Theorem 1.1 axioms {s.axioms}"
  let mut used := 0
  for line in lines.toList.drop 1 do
    let [_, _, decl, _, kind] := line.trim.splitOn "\t"
      | throwError "Malformed reference row {line}"
    if decl.isEmpty then
      unless kind == "file" do throwError "Missing declaration in {line}"
      continue
    let n := decl.toName
    unless env.contains n do throwError "Unknown declaration {n}"
    let main := s.visited.contains n
    unless kind == (if main then "main" else "additional") do
      throwError "Incorrect dependency classification for {n}"
    unless names.contains n do
      names := names.insert n
      refs := refs.push n
      if main then used := used + 1
  unless refs.size == 1857 do throwError "Unexpected reference count {refs.size}"
  let (_, allRefs) := ((refs.forM CollectAxioms.collect).run env).run s
  for ax in allRefs.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Checked {refs.size} declarations, {used} used by Theorem 1.1. Axioms {allRefs.axioms}"

-- Arithmetic of the retained interval and the powers used in Section 9.
namespace Critical.Section9Checks
open Critical.Shield.Alarm.Mass.Force
example : (quota 4 - 2, quota 5 - 2, quota 6 - 2) = (1262,1518,1774) := by decide
example : (1 / 64 - 6 / 512 : ℚ) = 1 / 256 := by norm_num
example : (1 / 40 - 1 / 64 : ℚ) = 3 / 320 := by norm_num
example : (5 * (1 / 2 - 2 / 40) : ℚ) = 9 / 4 := by norm_num
example : (1262 / 512 : ℚ) > 2 + 1 / 100 := by norm_num
example : (1755 - 1536 : ℕ) = 219 ∧ (512 - (1536 - 1262) : ℕ) = 238 ∧
    (1755 - 1024 : ℕ) ≥ 640 := by decide
end Critical.Section9Checks

namespace Critical.HeatFactorCheck
open PAM4D FixedMass Critical.Modes

/-- Each endpoint uses a quarter of the kinetic heat factor. -/
theorem heat_at_one_end {G : KineticMatrix} (hG : matrixCube G (1/8))
    (p : Coordinates 4) (r : ℝ) :
    Real.exp (r^2 * squareSum p / 16 - r^2 * matrixForm G p / 4) ≤
      Real.exp (-(r^2 * squareSum p) / 16) ∧
    Real.exp (-(r^2 * squareSum p) / 16) ≤ 1 := by
  have hp : 0 ≤ squareSum p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := mul_le_mul_of_nonneg_left (hG.elliptic p).1 (sq_nonneg r)
  constructor
  · apply Real.exp_le_exp.mpr
    linarith only [h]
  · apply Real.exp_le_one_iff.mpr
    linarith only [mul_nonneg (sq_nonneg r) hp]

#print axioms heat_at_one_end
end Critical.HeatFactorCheck

namespace Critical.D1Checks
-- Coefficients in P_G at u=v=x=y=1 and the cost of the two differences.
example : (10+20+20+4+8+20+12*(1+1)+6+16+(1+1)*(16+28) : ℕ) = 216 := by decide
example : (3+216*3 : ℕ) = 651 := by decide
example : (1536:ℕ) > 1262 := by decide
end Critical.D1Checks
