import PaperAlignment.PrefixChargeCost
import PaperAlignment.PrefixChargeMove

/-! Any radius on a pre-decision arc is within an explicit o(1/L) of
the retained variance, or of the initial variance for the early arcs. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance paperChargeArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {i j : ℕ} {u x y g A D : ℝ}

open OffBall.Source.Boot
local notation "μ₀" => (law P : Measure (Space Ω))

def prefixVariance (P : ProbabilityMeasure Ω) (a : Course (Space Ω) m) (i : ℕ) (x : ℝ) :=
  ProbabilityTheory.variance (Kernel.constant (courseField a i x)) (supply P)

theorem PeelControl.charge_move (h : PeelControl W φ q m L B J rates e)
    (hu : e.z ≤ 1) (hm : m.Profiles) :
    ∀ᶠ N in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {b : Visit (law P : Measure (Space Ω)) s}, b.p.i.length = N →
      AdmissibleRecord W φ q m L B J b.p → priorSafe b.p P b.j →
      ∀ y ∈ b.p.r.arc b.j, closeCap b rates φ J y →
      ∀ i ≤ b.j, ∀ x ∈ b.p.r.arc i, x ≤ y → y-x ≤ 21*Real.log N →
        N * |prefixVariance P b.p b.j y - prefixVariance P b.p i x| ≤
          (2+q.setup.loss.K)*tiny N := by
  filter_upwards [h.mean.pre_advance hu hm,late_charge_cost q.setup.loss.pos.le] with N hf hn
  intro s b hb ha hp y hy hc i hi x hx hxy ht
  subst N
  have ha' := hf rfl ha hp y hy hc
  have ho := ha.origin
  have hj : (b.j:ℝ) ≤ q.setup.loss.K*b.p.i.length :=
    (Nat.cast_le.mpr b.inside.le).trans (b.p.r.count.trans
      (mul_le_mul_of_nonneg_left ho.start.low q.setup.loss.pos.le))
  have hy' := full_arc (b:=b) le_rfl hy
  have hx' := full_arc (b:=b) hi hx
  rw [prefixVariance,prefixVariance,track_field (full b) ho hi hx',
    track_field (full b) ho (j:=b.j) le_rfl hy']
  exact (mul_le_mul_of_nonneg_left
    (ha'.interval_charge ho hi le_rfl hx' hy' hxy le_rfl) b.p.i.length_pos.le).trans (hn hj ht)

theorem PeelControl.charge_late (h : PeelControl W φ q m L B J rates e)
    (hu : e.z ≤ 1) (hm : m.Profiles) :
    ∀ᶠ N in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {b : Visit (law P : Measure (Space Ω)) s}, b.p.i.length = N →
      AdmissibleRecord W φ q m L B J b.p → priorSafe b.p P b.j →
      ∀ y ∈ b.p.r.arc b.j, closeCap b rates φ J y →
      ∀ r : b.Retained, N * |prefixVariance P b.p b.j y -
        ProbabilityTheory.variance (Kernel.constant r.effective) μ₀| ≤
          (2+q.setup.loss.K)*tiny N := by
  filter_upwards [h.charge_move hu hm,eventually_ge_atTop (2:ℝ)] with N hf hn
  intro s b hb ha hp y hy hc r
  subst N
  have ht := right_mem_Icc.mpr (r.ordered _ le_rfl)
  have he : prefixVariance P b.p r.k (cutPoint b) =
      ProbabilityTheory.variance (Kernel.constant r.effective) μ₀ := by
    rw [prefixVariance,show cutPoint b = _ from r.log_last.symm,retained_field ha.origin r le_rfl ht,
      r.final_field _ le_rfl]
    rfl
  rw [← he]
  exact hf (b:=b) rfl ha hp y hy hc r.k r.prior (cutPoint b)
    (by rw [show cutPoint b = _ from r.log_last.symm]; exact scan_arc r.prior (retained_arc r le_rfl ht))
    ((cut_before hn).trans hy.1)
    (by linarith only [hy.2,cut_length b,Real.log_nonneg ha.origin.regular.large.le])

end Critical.Shield.Method
