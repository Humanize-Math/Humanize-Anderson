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
local instance annulusFrozenSpliceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical Cylindrical.Local
open scoped InnerProductSpace

/-- Each layer may reveal its own measurable part of the torus. -/
structure Reveal where
  region : ℕ → Set UnitTorus
  measured : ∀ i, MeasurableSet (region i)

namespace Reveal

variable (U : Reveal)

def part (i : ℕ) := projection (U.region i) (U.measured i)

theorem part_inside (i : ℕ) (f : RealTorusL2) : Supported (U.part i f) (U.region i) := by
  filter_upwards [cut_ae _ (U.measured i) f] with x hx
  intro hn
  exact hx.trans (indicator_of_not_mem hn _)

theorem part_stable (i : ℕ) (f : RealTorusL2) : U.part i (U.part i f) = U.part i f :=
  (supported_iff (U.measured i) _).mp (U.part_inside i f)

theorem part_outside (i : ℕ) (f : RealTorusL2) :
    Supported (f-U.part i f) (U.region i)ᶜ := by
  filter_upwards [cut_ae _ (U.measured i) f,Lp.coeFn_sub f (U.part i f)] with x hx ht
  intro hn
  rw [ht,Pi.sub_apply,sub_eq_zero]
  exact (hx.trans (indicator_of_mem (not_not.mp hn) _)).symm

theorem part_local {V : Set UnitTorus} {f : RealTorusL2}
    (i : ℕ) (hf : Supported f V) : Supported (U.part i f) V := by
  filter_upwards [cut_ae _ (U.measured i) f,hf] with x hx hv
  intro hn
  exact hx.trans (by by_cases h : x ∈ U.region i <;> simp [h,hv hn])

theorem part_split (i : ℕ) (f : RealTorusL2) :
    ‖f‖^2 = ‖U.part i f‖^2 + ‖f-U.part i f‖^2 := by
  have he := separate (U.part_inside i f) (U.part_outside i f) disjoint_compl_right
  have hs := norm_add_sq_real (U.part i f) (f-U.part i f)
  rw [he,add_sub_cancel, mul_zero,add_zero] at hs
  exact hs

def front (x : Tape) : Tape := fun i f => x i (U.part i f)

theorem front_meas : Measurable U.front :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun _ =>
    (measurable_pi_apply _).comp (measurable_pi_apply i)

/-- Subtracting the fresh coordinate at zero gives exact agreement on
the revealed data even off the support of the Gaussian law. -/
def splice (z : Tape × Tape) : Tape :=
  fun i f => z.1 i (U.part i f) + (z.2 i (f-U.part i f) - z.2 i 0)

theorem front_splice (z : Tape × Tape) : U.front (U.splice z) = U.front z.1 := by
  funext i f
  simp only [front,splice,U.part_stable,sub_self,add_zero]

theorem splice_front (z : Tape × Tape) : U.splice (U.front z.1,z.2) = U.splice z := by
  funext i f
  simp only [front,splice,U.part_stable]

theorem splice_meas : Measurable U.splice :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun _ =>
    ((measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)).add
    (((measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_snd)).sub
      ((measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_snd)))

private theorem splice_one (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (i : ℕ) :
    ((P : Measure Ω).prod P).map (fun z f => W.evaluate (U.part i f) z.1 +
        (W.evaluate (f-U.part i f) z.2 - W.evaluate 0 z.2)) =
      (P : Measure Ω).map (fun z f => W.evaluate f z) := by
  let d := Gauss.ofWhite W
  let A := (U.part i).toLinearMap
  let B := LinearMap.id - A
  refine d.mixed A B (U.part_split i) (fun z f => W.evaluate (U.part i f) z.1 +
      (W.evaluate (f-U.part i f) z.2 - W.evaluate 0 z.2)) ?_ ?_
  · exact measurable_pi_lambda _ fun _ =>
      ((W.measurable_evaluate _).comp measurable_fst).add
      (((W.measurable_evaluate _).comp measurable_snd).sub
        ((W.measurable_evaluate _).comp measurable_snd))
  intro f
  have h : ∀ᵐ z ∂(P : Measure Ω), W.evaluate 0 z = 0 := by
    simpa [d,Gauss.ofWhite] using d.scalar 0 0
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h] with z hz
  rw [hz,sub_zero]
  rfl

def refresh (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    Transform W (tapeLaw W) where
  act := U.splice
  law := by
    let Q (i : ℕ) (z : (RealTorusL2 → ℝ) × (RealTorusL2 → ℝ)) (f : RealTorusL2) :=
      z.1 (U.part i f) + (z.2 (f-U.part i f) - z.2 0)
    refine tape_product W Q (fun _ => ?_) (U.splice_one W)
    exact measurable_pi_lambda _ fun _ =>
      ((measurable_pi_apply _).comp measurable_fst).add
      (((measurable_pi_apply _).comp measurable_snd).sub
        ((measurable_pi_apply _).comp measurable_snd))
  localize := by
    intro V x y h d j f hf
    exact congrArg (· + (d j (f-U.part j f) - d j 0)) (h j _ (U.part_local j hf))

end Reveal
end Pieces
end Critical.Tangent.Even
