import Critical.AnnulusFrozenMix
import Critical.AnnulusFrozenProducts
import Critical.AnnulusFrozenTransform

noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 230000

variable {α V : Type} [m₀ : MeasurableSpace α] [NormedAddCommGroup V]
  {μ : Measure α} {p : ℕ} {f : α → V} {B C : ℝ} {E : Set α}

open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance annulusFrozenRotateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical

def roll (t : ℝ) (z : Tape × Tape) (j : ℕ) (f : RealTorusL2) :=
  Real.cos t * z.1 j f + Real.sin t * z.2 j f

theorem roll_measurable : Measurable (fun z : ℝ × Tape × Tape => roll z.1 z.2) := by
  refine measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun f => ?_
  exact ((Real.measurable_cos.comp measurable_fst).mul ((measurable_pi_apply f).comp
    ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)))).add
    ((Real.measurable_sin.comp measurable_fst).mul ((measurable_pi_apply f).comp
    ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))))

private theorem roll_one (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (t : ℝ) :
    ((P : Measure Ω).prod P).map (fun z f => Real.cos t * W.evaluate f z.1 +
        Real.sin t * W.evaluate f z.2) =
      (P : Measure Ω).map (fun z f => W.evaluate f z) := by
  let d := Gauss.ofWhite W
  let A := Real.cos t • (LinearMap.id : RealTorusL2 →ₗ[ℝ] RealTorusL2)
  let B := Real.sin t • (LinearMap.id : RealTorusL2 →ₗ[ℝ] RealTorusL2)
  have he (f : RealTorusL2) : ‖f‖^2 = ‖A f‖^2+‖B f‖^2 := by
    simp only [A,B,LinearMap.smul_apply,LinearMap.id_apply,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs,←add_mul,Real.cos_sq_add_sin_sq,one_mul]
  refine d.mixed A B he (fun z f => Real.cos t * W.evaluate f z.1 +
    Real.sin t * W.evaluate f z.2) ?_ ?_
  · exact measurable_pi_lambda _ fun f =>
      (measurable_const.mul ((W.measurable_evaluate f).comp measurable_fst)).add
      (measurable_const.mul ((W.measurable_evaluate f).comp measurable_snd))
  intro f
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (d.scalar (Real.cos t) f),
    Measure.quasiMeasurePreserving_snd.ae (d.scalar (Real.sin t) f)] with z hz ht
  exact congrArg₂ (· + ·) hz.symm ht.symm

def mehler (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (t : ℝ) : Transform W (tapeLaw W) where
  act := roll t
  law := by
    let Q (_ : ℕ) (z : (RealTorusL2 → ℝ) × (RealTorusL2 → ℝ)) (f : RealTorusL2) :=
      Real.cos t * z.1 f + Real.sin t * z.2 f
    refine tape_product W Q (fun _ => ?_) (fun _ => roll_one W t)
    exact measurable_pi_lambda _ fun f =>
      (measurable_const.mul ((measurable_pi_apply f).comp measurable_fst)).add
      (measurable_const.mul ((measurable_pi_apply f).comp measurable_snd))
  localize := by
    intro U x y h d j f hf
    simp only [roll,h j f hf]

theorem RawMajor.mehler_root {F : Tape → ℝ} (h : RawMajor W ρ (2*p) F a b r)
    (hp : p ≠ 0) (t : ℝ) :
    RawMajor W ρ (2*p) (fun z => Real.sqrt
      (∫ d, ‖F (roll t (z,d))‖^2 ∂tapeLaw W)) a b r :=
  (mehler W t).major hp h

end Pieces
end Critical.Tangent.Even
