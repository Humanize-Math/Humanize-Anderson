import Critical.TransitScanMark

/-! The entry clause of the return test is measured on the very
mesh used to construct the initial sweep. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitScanInitialInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

variable {β N M R A H L B J : ℝ} {q : Plan β} {m : Method q.setup}
open MeanPath

open Trajectory.Chart Critical.Shooting
variable {i : Cutoff} {x D : ℝ} {b : MassBox φ} {rates : Contact.Rates}

theorem mass_box_large (φ : UnitTorusMollifier) (D : ℝ) (hb : 0 < B) :
    ∀ᶠ R in atTop, ∀ b : MassBox φ, b.clip = B → b.B = R → D ≤ b.M := by
  filter_upwards [eventually_ge_atTop (D/(8*B))] with R hR b hc he
  have hc' : 8*B*b.c^2 ≤ 1 := by
    have hu := b.localSize
    rw [hc] at hu
    linarith only [hu]
  have hz : (b.c*Real.exp (-1))^2 ≤ b.c^2 :=
    pow_le_pow_left₀ (mul_nonneg b.pos.2.2.2.le (Real.exp_pos _).le)
      (mul_le_of_le_one_right b.pos.2.2.2.le (Real.exp_le_one_iff.mpr (by norm_num))) 2
  have hl : b.B ≤ b.c^2*b.M := by
    refine le_trans ?_ (b.wide.trans (mul_le_mul_of_nonneg_right hz b.pos.2.1.le))
    have := b.pos.1
    have hp : 0 ≤ (4/3)*b.c^4*φ.exists_initialNoiseTest_scale.choose^2 := by positivity
    linarith
  rw [← he,div_le_iff₀ (by positivity : 0 < 8*B)] at hR
  linarith only [hR,mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 8*B),
    mul_le_mul_of_nonneg_right hc' b.pos.2.1.le]

theorem top_active {v : Chart} (h : v.Launches φ W q m i x i.last B D rates)
    (hD : D ≤ b.M)
    {β' : ℝ} (hs : ∀ c ∈ points (b.ends i), Trajectory.Body.Safe β' J i.length (Trajectory.Body.entry i c)) :
    x ∈ points (b.ends i) ∧ ActivePoint φ W q m B D rates
      (record i.length_pos (Trajectory.Body.entry i x)) := by
  obtain ⟨N,a,hi,hc,hg,hw,ha⟩ := h
  rw [cutoffAt,if_neg (lt_irrefl _)] at hi
  rw [if_neg (lt_irrefl _)] at hc
  rw [matrixAt,if_neg (lt_irrefl _)] at hg
  rw [Record.Point.g,hi,hc] at hw
  have hh : |x-1| ≤ b.offset i := hw.le.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD i.variance_pos.le) (sq_nonneg _))
  have hd : x ∈ points (b.ends i) := by
    change 1-b.offset i ≤ x ∧ x ≤ 1+b.offset i
    rw [abs_le] at hh
    constructor <;> linarith only [hh.1,hh.2]
  obtain ⟨hc',_,hg'⟩ := values i.length_pos _ (hs x hd).toInside
  exact ⟨hd,recovered_point (hi.trans (entry_cut i.length_pos (hs x hd).toInside).symm)
    (hc.trans hc'.symm) (hg.trans (hg'.trans (Trajectory.Body.initial i x)).symm) ha⟩

theorem Launch.Measured.initial_mark {k : ℕ} {t : Launch W i b}
    (ht : t.Measured m 2 B J A) (hs : Nonempty (Gauge W φ m B i.length))
    (hk : scale k ≤ i.length) (hH : rates.height φ (β/2/2) D + 1 ≤ b.B)
    (hA : 6*b.B ≤ A) (ctrl : Control W φ m 2 B J b.B A k)
    (hj : JumpTest W φ m B i.length)
    (hx : x ∈ points (b.ends i)) (hv : Trajectory.Body.Safe β J i.length (Trajectory.Body.entry i x))
    (h : ActivePoint φ W q.half.half m.half.half B D rates
      (record i.length_pos (Trajectory.Body.entry i x))) :
    |t.F x| ≤ b.B := by
  obtain ⟨N,p,r,h',hi,hg,he⟩ := ht
  have hn := p.size.length
  rw [hi] at hn
  subst N
  obtain ⟨s,hv'⟩ := hs.some.match_entry p r h' hi hg
  have hb := s.scan_reading b.pos.1 hH hA ctrl rfl hk hj hv i.length_pos h
  rw [hv' x hv.toInside] at hb
  rwa [(he x hx).2.1]

end Critical.Shield.Method.Vary
