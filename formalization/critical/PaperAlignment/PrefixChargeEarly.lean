import PaperAlignment.PrefixChargeBirth

/-! Transport from the first surface when the observation is microscopic. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance paperChargeEarlyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1250000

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

theorem prefix_seed_limit (hm : m.Profiles) (hb : 0 < B)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, AdmissibleRecord W φ q m L B J (v n).p)
    (hx : Tendsto (fun n => 1+(v n).p.x) atTop (𝓝 M)) (hp : 0 < M) :
    Tendsto (fun n => length v n * prefixVariance P (v n).p 0 ((v n).p.r.logPoint 0))
      atTop (𝓝 (Alarm.variance M)) := by
  obtain ⟨C,hC,hc⟩ := start_charge_error W φ m L J hm hb
  let g (n : ℕ) := coupling (v n).p.i.strength (v n).p.i.ε
  have hs : Tendsto (fun n => length v n * (g n)^2) atTop (𝓝 (Alarm.variance M)) :=
    scaled_seed_clock hl ha hx hp
  have hg : Tendsto g atTop (𝓝 0) := by
    have hu := (hs.div_atTop hl).sqrt
    rw [Real.sqrt_zero] at hu
    refine hu.congr' (.of_forall fun n => ?_)
    have hx : 0 < g n := div_pos (v n).p.i.coupling_pos (Real.sqrt_pos.mpr (v n).p.i.length_pos)
    change Real.sqrt (length v n * (g n)^2 / length v n) = _
    rw [mul_div_cancel_left₀ _ (v n).p.i.length_pos.ne',Real.sqrt_sq hx.le]
  have he := (hs.mul hg.sqrt).const_mul C
  rw [Real.sqrt_zero,mul_zero,mul_zero] at he
  refine hs.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ he)
  filter_upwards [hl.eventually hc] with n hn
  have hp := (v n).p.i.length_pos
  rw [dist_comm,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left (hn (b:=v n) (ha n) rfl) hp.le).trans_eq
    (by change length v n * (C * ((g n)^2*Real.sqrt (g n))) = C * _; ring)

theorem PeelControl.early_variance_limit (h : PeelControl W φ q m L B J rates e)
    (hu : e.z ≤ 1) (hm : m.Profiles) (hb : 0 < B)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, CapPrefix W φ L B J rates (v n))
    (hM : Tendsto (margin v) atTop (𝓝 M)) (hp : 0 < M)
    (he : ∀ n, EarlyDecision (v n)) {t : ℕ → ℝ}
    (ht : ∀ n, t n ∈ (v n).p.r.arc (v n).j)
    (hc : ∀ n, closeCap (v n) rates φ J (t n)) :
    Tendsto (fun n => length v n * prefixVariance P (v n).p (v n).j (t n))
      atTop (𝓝 (Alarm.variance M)) := by
  have hs := prefix_seed_limit hm hb hl (fun n => (ha n).record) (early_offset_limit hl hM he) hp
  have hf := (tiny_zero.comp hl).const_mul (2+q.setup.loss.K)
  rw [mul_zero] at hf
  refine hs.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hf)
  filter_upwards [hl.eventually (h.charge_move hu hm)] with n hn
  rw [dist_comm,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (show 0 < length v n from (v n).p.i.length_pos)]
  exact hn (b:=v n) rfl (ha n).record (ha n).safe (t n) (ht n) (hc n)
    0 (Nat.zero_le _) _ ((v n).p.r.arc_left 0)
    (((v n).p.r.logPoint_mono (Nat.zero_le _)).trans (ht n).1)
    ((sub_le_sub_right (ht n).2 _).trans (he n))

end Critical.Shield.Method
