import Critical.AlarmPDEPaths
import FixedMass.RareMarkedFormEnergy
import FixedMass.RareMarkedL1Morrey

/-! Recover the solution class used by the activated-site comparison.
The added potential is built as a series on the surviving cells.
Local concentration implies its summability on the solution. A
positive fractional heat rate and the Bessel-kernel bootstrap yield
the critical fourth moment in the physical Euclidean chart. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology
set_option maxHeartbeats 960000

structure CellLimits (u : EuclideanRealL2) where
  B : ℕ → Coordinates 4 → ℝ
  μ : ℝ
  pos : 0 < μ
  nonnegative : ∀ i, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), 0 ≤ B i x
  measurable : ∀ i, AEStronglyMeasurable (B i) volume
  count : ℕ
  centre : ℕ → Fin count → Coordinates 4
  cover : ∃ a b A : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ 0 < A ∧
    (∀ i x, ‖B i x‖ ≤ 2*((b*a^i)^2)⁻¹) ∧
    (∀ i x, B i x ≠ 0 → ∃ j, x ∈ Metric.closedBall (centre i j) (A*(b*a^i)))
  morrey : ∃ ω M : ℝ, 0 < ω ∧ 0 ≤ M ∧ ∀ (z : Coordinates 4) {r : ℝ}, 0 < r →
    (∫ x in Metric.closedBall z r, (u x)^2) ≤ M*r^(2*ω)
  regular : ∃ C β : ℝ, 0 ≤ C ∧ 0 < β ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 → ‖rareEuclideanHeatAtTime t u-u‖ ≤ C*t^β

variable {u h f : EuclideanRealL2} {s : ℝ} {hs : 0 < s}

namespace CellLimits
variable (d : CellLimits u)

def charge (k : RareWeakPDETest) (j : ℕ) :=
  d.μ * (∫ x, k.value x * d.B j x * u x)

theorem mass : (∀ i, Integrable (fun x => d.B i x*u x)) ∧
    Summable (fun i => ∫ x,‖d.B i x*u x‖) := by
  obtain ⟨a,b,A,ha,ha',hb,hA,hsize,hcover⟩ := d.cover
  obtain ⟨ω,M,hω,hM,hw⟩ := d.morrey
  exact rare_marked_L1_and_summability_of_morrey_covers u d.B d.centre ha ha' hb hA
    hω hM hw d.measurable hsize hcover

theorem summable (k : RareWeakPDETest) : Summable (d.charge k) := by
  obtain ⟨C,hC⟩ := k.compact.exists_bound_of_continuous k.smooth.continuous
  refine Summable.of_norm_bounded (fun i => (d.μ*C)*(∫ x, ‖d.B i x*u x‖))
    (d.mass.2.mul_left _) (fun i => ?_)
  dsimp only
  rw [charge,norm_mul,Real.norm_of_nonneg d.pos.le,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) d.pos.le
  rw [← integral_const_mul]
  have hi := d.mass.1 i
  have hh : Integrable (fun x => k.value x*d.B i x*u x) := by
    simpa only [mul_assoc] using hi.bdd_mul k.smooth.continuous.aestronglyMeasurable
      ⟨C,hC⟩
  refine integral_mono hh.norm (hi.norm.const_mul C) fun x => ?_
  rw [mul_assoc,norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

def Tested (h f : EuclideanRealL2) {s : ℝ} (hs : 0 < s) : Prop :=
  ∀ k : RareWeakPDETest,
    ⟪k.negativeLaplacianAsLp,u⟫_ℝ + ⟪k.asLp,rareEuclideanCorrection hs u⟫_ℝ -
      (∫ x, h x*k.value x*u x) + (∑' i, d.charge k i) = ⟪k.asLp,f⟫_ℝ

theorem solution (ht : TalentiSharpSobolev4) (he : d.Tested h f hs) :
    Nonempty (Solution h u f hs) := by
  obtain ⟨C,β,hC,hβ,ha⟩ := d.regular
  let L := rareEuclideanCorrection hs
  obtain ⟨du,hd,_,_⟩ := rare_marked_form_energy_of_limit_tests ht u f L hC hβ ha h
    (Lp.memLp h) d.B d.pos d.nonnegative d.mass.1 d.mass.2 he
  have hu := (ht u (fun i => du i) (Lp.memLp u) (fun i => Lp.memLp (du i)) hd).1
  let Q := rareSummedAddedPotential d.B
  have hQ : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), 0 ≤ Q x := by
    filter_upwards [ae_all_iff.2 d.nonnegative] with x hx
    exact tsum_nonneg hx
  have hc := integrable_rareSummedAddedPotential_mul d.B u d.mass.1 d.mass.2
  refine ⟨⟨Q,d.μ,d.pos,hQ,hu,hc,?_⟩⟩
  have hh := hasWeakNegativeLaplacian4_of_marked_limit_tests u f L h (Lp.memLp h)
    d.B d.μ d.mass.1 d.mass.2 he
  intro k
  rw [hh k]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f (L u)] with x hx
  change (f x-(L u) x+h x*u x-d.μ*Q x*u x)*k.value x =
    ((f-L u:EuclideanRealL2) x + rareFormFirstSource h Q d.μ u x)*k.value x
  rw [hx,Pi.sub_apply,rareFormFirstSource]
  ring

end CellLimits
end Critical.Shield.Alarm

