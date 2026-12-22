import Critical.TangentThirdPatch
import Critical.OriginTouchTape

noncomputable section
namespace Critical.Shield.Method.Paths
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ ψ : UnitTorusMollifier)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (i : Cutoff) {j : ℕ} {ε : ℕ → ℝ} {D R : ℝ} 

local notation "μ" => (Seed.product P : Measure (ℕ → Ω))


open Trajectory.FirstContact.Outer.Residual


def ThreeTape (P : ProbabilityMeasure Ω) (T : Ω → Tape j) (D : ℝ) :=
  ∀ {R : ℝ} {x y z : UnitTorus}, 0 < R → D ≤ R → 32*R ≤ dist x y → 32*R ≤ dist x z →
    ∀ F G H : Tape j → ℂ, Measurable F → Measurable G → Measurable H →
    IndepFun (patched T x R F) (fun u => (patched T y R G u, patched T z R H u)) (P : Measure Ω)

theorem joint_three (hj : j < r.k) (hφ : m.padding φ i r j ≤ D)
    (hψ : m.padding ψ i r j ≤ D) :
    ThreeTape (Seed.product P) (jointTape W φ ψ m r i j) D := by
  intro R x y z hr hu hxy hxz F G H hF hG hH
  let ξ (n : ℕ) := if n=0 then φ else ψ
  let T := mixed W ξ m r (fun _ => i) j
  have hh : ∀ n, m.padding (ξ n) i r j ≤ D := by
    intro n;unfold ξ;split <;> assumption
  have hi := patched_three W ξ m r (fun _ => i) hj x y z
    (R:=12*R) (by positivity) hr hh (by linarith only [hu,hxy,hr]) (by linarith only [hu,hxz,hr])
  have he (f : Tape (j+1) → ℂ) (z) :
      patched (jointTape W φ ψ m r i j) z R f =
        (f ∘ merge) ∘ (patch z (12*R) R ∘ T) := by
    funext u
    simp only [patched,Function.comp_apply,merge_patch]
    rfl
  simp only [he]
  exact hi.comp (hF.comp merge_meas)
    (((hG.comp merge_meas).comp measurable_fst).prodMk ((hH.comp merge_meas).comp measurable_snd))

end Critical.Shield.Method.Paths
