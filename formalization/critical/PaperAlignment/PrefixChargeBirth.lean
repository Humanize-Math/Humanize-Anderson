import PaperAlignment.PrefixChargeInitial
import PaperAlignment.PrefixChargeLimit

/-! The scalar clock on the first O(log L) portion of the physical path. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance paperChargeBirthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem prefix_margin_eq (b : Visit (law P : Measure (Space Ω)) scope) :
    b.site.margin = 1+b.p.x - (b.p.r.logPoint (b.j+1)-b.p.r.logPoint 0)/b.p.i.length := by
  have ht := b.p.r.pos (b.j+1)
  have hb : 0 < b.p.τ := b.p.r.start ▸ b.p.r.pos 0
  change 1+b.p.x - Seed.elapsed b.p.i b.p.τ (b.p.r.t (b.j+1)) = _
  rw [Mesh.logPoint,Mesh.logPoint,min_eq_left b.inside,Nat.zero_min,b.p.r.start,Seed.elapsed,
    Real.log_div (by positivity) (by positivity)]

def EarlyDecision (b : Visit (law P : Measure (Space Ω)) scope) :=
  b.p.r.logPoint (b.j+1) - b.p.r.logPoint 0 ≤ 21 * Real.log b.p.i.length

theorem early_offset_limit (hl : Tendsto (length v) atTop atTop)
    (hM : Tendsto (margin v) atTop (𝓝 M)) (he : ∀ n, EarlyDecision (v n)) :
    Tendsto (fun n => 1+(v n).p.x) atTop (𝓝 M) := by
  have hs : Tendsto (fun n => 21*Real.log (length v n)/length v n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,mul_div_assoc,mul_zero] using
      ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl).const_mul 21)
  refine hM.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hs)
  rw [dist_comm,Real.dist_eq,Alarm.margin,prefix_margin_eq,sub_sub_cancel,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr ((v n).p.r.logPoint_mono (Nat.zero_le _)))
      (v n).p.i.length_pos.le)]
  exact div_le_div_of_nonneg_right (he n) (v n).p.i.length_pos.le

theorem scaled_seed_clock (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, AdmissibleRecord W φ q m L B J (v n).p)
    (hx : Tendsto (fun n => 1+(v n).p.x) atTop (𝓝 M)) (hp : 0 < M) :
    Tendsto (fun n => length v n * (coupling (v n).p.i.strength (v n).p.i.ε)^2)
      atTop (𝓝 (Alarm.variance M)) := by
  obtain ⟨r⟩ := AdmissibleRecord.reference hl ha
  have hc : Tendsto (fun n => coefficient (r.G n)) atTop (𝓝 (2*Real.pi^2)) := by
    have hh : Continuous (fun g : KineticMatrix => Real.sqrt g.det) :=
      Real.continuous_sqrt.comp (continuous_id.matrix_det)
    simpa only [coefficient,Matrix.det_one,Real.sqrt_one,Function.comp_def,mul_one] using
      (((hh.tendsto _).comp r.near).const_mul (2*Real.pi^2))
  refine (hc.div hx hp.ne').congr' (.of_forall fun n => ?_)
  have hu := Visit.Retained.strength_clock (r.clock n)
  have hh : coefficient (r.G n) = (1+(v n).p.x)*(v n).p.i.strength^2 :=
    (div_eq_iff (pow_ne_zero _ (v n).p.i.coupling_pos.ne')).mp hu
  have hn := (v n).p.i.length_pos
  have hz : 0 < 1+(v n).p.x := by
    have hm := (ha n).origin.regular.margin _ (v n).inside
    have hβ := q.beta
    have hd := (v n).p.r.logPoint_mono (Nat.zero_le ((v n).j+1))
    have hj : β/3 ≤ (v n).site.margin := hm.1
    rw [prefix_margin_eq] at hj
    linarith only [hβ,hj,div_nonneg (sub_nonneg.mpr hd) hn.le]
  change coefficient (r.G n) / (1+(v n).p.x) =
    (v n).p.i.length * ((v n).p.i.strength / Real.sqrt (v n).p.i.length)^2
  rw [hh,div_pow,Real.sq_sqrt hn.le]
  field_simp

end Critical.Shield.Method
