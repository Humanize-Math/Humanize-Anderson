import PaperAlignment.PrefixChargeArc

/-! The limiting variance is measured directly on the inverse at the
observation, with no cap beyond this point. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance paperChargeLimitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {M : ℝ}

theorem PeelControl.retained_variance_limit (h : PeelControl W φ q m L B J rates e)
    (hu : e.z ≤ 1) (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, CapPrefix W φ L B J rates (v n))
    (hM : Tendsto (margin v) atTop (𝓝 M)) (hp : 0 < M)
    (step : ∀ n, (v n).Retained) :
    Tendsto (fun n => length v n * ProbabilityTheory.variance
      (Kernel.constant (step n).effective) μ₀) atTop (𝓝 (Alarm.variance M)) := by
  have he := h.mean.retained_bare hu hm hmv hb hl ha
  have hr := fun n => (ha n).record
  have hd := mass_of_bare hl hr step hm hmv (he.mono fun n h' => h' (step n))
  exact Visit.Retained.mass step (fun n => (hr n).origin) hl hM hp hd

theorem PeelControl.arc_variance_limit (h : PeelControl W φ q m L B J rates e)
    (hu : e.z ≤ 1) (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, CapPrefix W φ L B J rates (v n))
    (hM : Tendsto (margin v) atTop (𝓝 M)) (hp : 0 < M)
    (step : ∀ n, (v n).Retained) {t : ℕ → ℝ}
    (ht : ∀ n, t n ∈ (v n).p.r.arc (v n).j)
    (hc : ∀ n, closeCap (v n) rates φ J (t n)) :
    Tendsto (fun n => length v n * prefixVariance P (v n).p (v n).j (t n))
      atTop (𝓝 (Alarm.variance M)) := by
  have hs := h.retained_variance_limit hu hm hmv hb hl ha hM hp step
  have he := (tiny_zero.comp hl).const_mul (2+q.setup.loss.K)
  rw [mul_zero] at he
  refine hs.congr_dist ?_
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ he
  filter_upwards [hl.eventually (h.charge_late hu hm)] with n hn
  rw [dist_comm,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (show 0 < length v n from (v n).p.i.length_pos)]
  exact hn (b:=v n) rfl (ha n).record (ha n).safe (t n) (ht n) (hc n) (step n)

end Critical.Shield.Method
