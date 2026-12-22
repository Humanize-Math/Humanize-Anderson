import Critical.AlarmBridgeSparse

/-! Resolve the mass derivative error as a finite sum of paired
increments of the true masks. Estimating all these pairings requires
only one fourth moment for each of the two terminal vectors. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmBridgePayInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace MassRay
variable (b : MassRay W φ m B N) {c v : ℝ} {k : ℕ}

open Trajectory.Chart

variable (norms : Collar.normalized m) {a : ℝ}
local notation "μ₀" => (Seed.product P : Measure (ℕ → Ω))

def updated (c : ℝ) (k : ℕ) (z : ℕ → Ω) :=
  Screen.correction q.setup.M (b.r.t (k+1)) (smoothAt b.r b.start.good.2.1.1 k)
    (Screen.multiplication (b.mask c k z))

def bill (c v : ℝ) (k : ℕ) (z : ℕ → Ω) :=
  let h := (b.slice norms).response
  (⟪h.u c z,(b.updated v k z - b.updated c k z) (h.u v z)⟫_ℂ).re

private theorem update_eq (hc : |c| ≤ 2*Real.exp (2*N)) (z : ℕ → Ω) (u : UnitTorusDomain) :
    (b.reached c).T z u =
      (m.live W φ b.p.i b.r B c b.p.kinetic (Readout.reference b.p) b.start.good.2.1.1
        b.r.k).start.A (restore W z) u +
        (Readout.reference b.p).L b.endFace.s (u:UnitTorusL2) := by
  let f (t : ℝ) := (m.live W φ b.p.i b.r B t b.p.kinetic (Readout.reference b.p)
    b.start.good.2.1.1 b.r.k).start.A (restore W z) u
  change f (compress N c) + (Readout.reference b.p).L b.endFace.s (u:UnitTorusL2) = _
  rw [show compress N c = c from Secant.Mass.clamp_id (abs_le.mp hc)]

theorem bill_eq (hc : |c| ≤ 2*Real.exp (2*N)) (hv : |v| ≤ 2*Real.exp (2*N)) (z : ℕ → Ω) :
    (b.slice norms).response.feedback c v z =
      ∑ k ∈ Finset.range b.r.k, b.bill norms c v k z := by
  let h := (b.slice norms).response
  let u := h.point v z
  have he := m.live_shift W φ b.p.i b.r B b.p.kinetic (Readout.reference b.p)
    b.start.good.2.1.1 c v (restore W z) u
  change (⟪h.u c z,((b.reached v).T z u - (b.reached c).T z u) -
    ((v-c:ℝ):ℂ) • (u:UnitTorusL2)⟫_ℂ).re = _
  rw [b.update_eq hv,b.update_eq hc,add_sub_add_right_eq_sub,he,inner_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [m.insert_eq,m.insert_eq]
  rfl

def fourthBound (c a : ℝ) :=
  TerminalFourth μ₀ (fun z => (b.reached c).G z zeroMode) ((factor β N)^2*N^a)

theorem charge (hm : |b.margin| ≤ 2*β/1000) (hn : 1 ≤ N) (hs : 4 ≤ β*N) (ha : 0 ≤ a)
    (hc : |c| ≤ 2*Real.exp (2*N)) (hv : |v| ≤ 2*Real.exp (2*N))
    (h₁ : b.tested c) (h₂ : b.tested v) (he : b.rows c v a)
    (hc' : b.fourthBound c a) (hv' : b.fourthBound v a) (hne : v ≠ c) :
    |((factor β N)⁻¹)^2 * (∫ z, (b.slice norms).response.feedback c v z ∂μ₀)| ≤
      (b.r.k:ℝ) * (3*q.setup.M*(N^a*Real.exp (-(β/4)*N))*N^a) * |v-c| := by
  let h := (b.slice norms).response
  let Φ := smoothAt b.r b.start.good.2.1.1
  let D (k : ℕ) := b.r.t (k+1)*(N^a*Real.exp (-(β/4)*N))*|v-c|
  let H := (factor β N)^2 * N^a
  let cost := fun k => insertMajorant (Φ k) (b.mask v k) (b.mask c k) (h.u c) (h.u v)
    (D k) H q.setup.M (b.r.t (k+1))
  have hk : 0 < factor β N :=
    cutoffGreenSymbol_pos (RealAxis.HeatSymbol.time_pos (β*N)) zero_lt_one
  have hp := zero_lt_one.trans_le hn
  have hi (k : ℕ) (hK : k ∈ Finset.range b.r.k) :
      LayerMoment μ₀ (Φ k) (b.mask v k) (b.mask c k) (h.u c) (h.u v) (D k) H := by
    have hu := TerminalFourth.smooth hc' (h.measurable_u c) b.r b.start.good.2.1.1 k
    have hw := TerminalFourth.smooth hv' (h.measurable_u v) b.r b.start.good.2.1.1 k
    have hb := b.small_energy norms hm hn hs ha hc hv h₁ h₂ he (Finset.mem_range.mp hK)
    refine ⟨?_,?_,hu.spatial,hw.spatial,hb.1,hu.random,hw.random,hb.2,hu.high,hw.high⟩
    · exact mul_pos (mul_pos (b.r.pos _) (mul_pos (Real.rpow_pos_of_pos hp _) (Real.exp_pos _)))
        (abs_pos.mpr (sub_ne_zero.mpr hne))
    · exact mul_pos (sq_pos_of_pos hk) (Real.rpow_pos_of_pos hp _)
  have he' (k : ℕ) : ∀ᵐ z ∂μ₀, k ∈ Finset.range b.r.k →
      |b.bill norms c v k z| ≤ cost k z := by
    by_cases hK : k ∈ Finset.range b.r.k
    · filter_upwards [(hi k hK).pairing q.setup.M (b.r.t (k+1))] with z hz
      exact fun _ => hz
    · exact .of_forall fun _ h' => (hK h').elim
  have hj : ∀ k ∈ Finset.range b.r.k, Integrable (cost k) μ₀ :=
    fun k hK => (hi k hK).int _ _
  have bound : |∫ z, (b.slice norms).response.feedback c v z ∂μ₀| ≤
      ∑ k ∈ Finset.range b.r.k, |q.setup.M/b.r.t (k+1)| * (3*D k*H) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_finset_sum _ hj) ?_).trans ?_
    · filter_upwards [ae_all_iff.mpr he'] with z hz
      rw [Real.norm_eq_abs,b.bill_eq norms hc hv]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k hK => hz k hK))
    · rw [integral_finset_sum _ hj]
      exact Finset.sum_le_sum (fun k hK => (hi k hK).bound _ _)
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left bound (sq_nonneg _)).trans_eq ?_
  have eq (k : ℕ) : |q.setup.M/b.r.t (k+1)| * (3*D k*H) =
      3*q.setup.M*(N^a*Real.exp (-(β/4)*N))*H*|v-c| := by
    have ht := b.r.pos (k+1)
    rw [abs_of_nonneg (div_nonneg q.setup.nonneg ht.le)]
    unfold D
    field_simp
    ring
  simp_rw [eq,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  unfold H
  field_simp
  ring

end MassRay
end Critical.Shield.Method.Vary

