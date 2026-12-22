import Critical.JointHighSupport
import Critical.AlarmRawWindow
import FixedMass.RareRayleighDilationBall

/-! Compact Euclidean tests see exactly the pre-change potential at
the fine cut when all the later neighbouring alarms are absent. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut.Look
open Set Point.High Classical

variable {b : Look Ω m} {K : ℝ} {v : ℕ → Look Ω m} {ω : ℕ → Space Ω}

def index (b : Look Ω m) :=
  if h : Nonempty (PointCut b.a b.j b.x) then (Classical.choice h).first else 0

theorem Valid.cut (h : b.Valid W φ L B J rates e K) (hn : 2 ≤ b.N) :
    ∃ c : PointCut b.a b.j b.x, c.first = b.index := by
  have hh := exists_cut hn h.level h.arc
  exact ⟨Classical.choice hh,by rw [index,dif_pos hh]⟩

private theorem scale (h : b.Valid W φ L B J rates e K) (hn : 2 ≤ b.N)
    {j : ℕ} (hj : b.index ≤ j) (hj' : j < b.j) :
    b.N * Real.exp b.x + 2*Real.sqrt (b.a.r.t (j+1)) <
      b.N^23*Real.sqrt (b.a.r.t (j+1)) := by
  let w := Real.sqrt (b.a.r.t (j+1))
  have hw : 0 < w := Real.sqrt_pos.mpr (b.a.r.pos _)
  have hN : 0 < b.N := b.a.i.length_pos
  obtain ⟨c,hc⟩ := h.cut hn
  have hh : fineTime b.a b.x ≤ b.a.r.logPoint (j+1) := by
    refine le_trans ?_ (b.a.r.logPoint_mono (Nat.succ_le_succ (hc.le.trans hj)))
    cases c with
    | initial he => exact he.le.trans (b.a.r.logPoint_mono (Nat.zero_le _))
    | mesh _ _ _ he => exact he.le
  have hi := Real.exp_le_exp.mpr hh
  rw [Mesh.logPoint,min_eq_left (hj'.trans_le h.level),
    Real.exp_log (Real.sqrt_pos.mpr (b.a.r.pos _)),fineTime_eq,Real.rpow_neg b.a.i.length_pos.le,
    show (20:ℝ) = (↑(20:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hi
  have hu : Real.exp b.x ≤ b.N^20*w := (inv_mul_le_iff₀ (by positivity : 0 < b.N^20)).mp hi
  have h₁ : 1 ≤ b.N^21 := one_le_pow₀ (by linarith only [hn] : 1 ≤ b.N)
  have h₂ : (2:ℝ)^2 ≤ b.N^2 := pow_le_pow_left₀ (by norm_num) hn _
  have h₃ : b.N^21 + 2 < b.N^23 := by
    rw [show (23:ℕ) = 21+2 from rfl,pow_add]
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (pow_nonneg hN.le 21)]
  refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hu hN.le) le_rfl) ?_
  convert mul_lt_mul_of_pos_right h₃ hw using 1
  unfold w
  ring

theorem Valid.unchanged (h : b.Valid W φ L B J rates e K)
    (hn : 2 ≤ b.N) {z : Space Ω} (hz : z ∉ b.alarms) {f : UnitTorusL2}
    (hf : Inside f b.u (b.N*Real.exp b.x)) :
    (b.a.pre b.j).V z f = (b.a.pre b.index).V z f := by
  obtain ⟨c,hc⟩ := h.cut hn
  have hl := hc.ge.trans c.index_le
  suffices hh : ∀ i, b.index ≤ i → i ≤ b.j →
      (b.a.pre i).V z f = (b.a.pre b.index).V z f from hh b.j hl le_rfl
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ i hi ih =>
    intro he
    exact (h.quiet hz hf he (scale h hn hi he)).trans (ih (Nat.le_of_succ_le he))

theorem lifted (hv : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (ω : ℕ → Space Ω) (k : RareWeakPDETest) :
    ∀ᶠ n in atTop, Inside (((v n).window (ω n)).view.adjoint k.asLp)
      (v n).u ((v n).N * Real.exp (v n).x) := by
  obtain ⟨M,hM⟩ := k.compact.isCompact.isBounded.subset_closedBall (0 : Coordinates 4)
  filter_upwards [eventually_support_subset_rareCenteredOpenCell (period hv hN ω) k,
    hN.eventually (eventually_ge_atTop M)] with n hn hm
  let w := (v n).window (ω n)
  letI : Fact (0 < w.L) := ⟨w.lpos⟩
  filter_upwards [w.test_lift k hn] with y hy hh
  rw [hy,w.testC_eq k hn]
  have h₀ : k.value (w.point y) = 0 := by
    by_contra ht
    have hu := hM (subset_tsupport k.value ht)
    rw [Metric.mem_closedBall,dist_zero_right] at hu
    apply hh
    change dist y w.z ≤ (v n).N*Real.exp (v n).x
    have hh' := rareTorusDilation_dist_zero w.L (rareTorusExpansion w.L (y-w.z))
    rw [rareTorusDilation_expansion,dist_eq_norm,sub_zero,← dist_eq_norm] at hh'
    rw [hh',show w.L⁻¹ = Real.exp (v n).x by unfold w; rw [length_eq,inv_inv],mul_comm (v n).N]
    exact mul_le_mul_of_nonneg_left (hu.trans hm) (Real.exp_pos _).le
  rw [h₀,mul_zero,Complex.ofReal_zero]

end PointCut.Look
end Critical.Shield.Method
