import Critical.AnnulusRateCertified
import Critical.TangentDuoSafe
import Critical.TangentFlatCells

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoCalibrationBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Shot

local instance duoCalibrationSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoCalibrationBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open Tangent.Cylindrical.Local

open scoped ScoreNoise





open OffBall


open Alarm.Selection

/-- At the physical input the rolling and actual measurements agree for
every strictly earlier time, including those after the old terminal cut. -/
theorem terminal_through {x : State} (s : Gauge W φ m B A)
    (ht : Through (s.sample x) P (-β*A) R) (hy : y < -β*A) :
    Through (s.rolling (- -A) x) P y R := by
  rw [neg_neg]
  apply (s.through s x le_rfl rfl hy).mpr
  exact fun i hi t ht₀ ht₁ => ht i hi t ht₀ (ht₁.trans hy.le)

theorem terminal_feedback (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hc : Clipping W φ ((crudePrice m+2)+10) B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ R₀ : ℝ, 10*R < R₀ →
    (∀ᶠ M in atTop, Reset.Available W φ m B (2*J) R₀ M) →
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State} {y : ℝ} (p : s.Shot y) (h : s.Room (-A,x,0)),
      (-A,x,0) ∈ Plate β J A → y < -β*A → Through (s.sample x) P (-β*A) (2*R) →
      (∀ᶠ u in 𝓝 (-A,x,0), s.Room u) → h.data.i.ε * φ.radius < 1 / 2 →
      let j := s.grid.firstFace y
      |∫ z in h.safe j, p.tested h (h.feedback j) z ∂ν₀| ≤ x.2.1/8 := by
  have hH : 0 ≤ crudePrice m + 2 := by
    have hh₀ : 108+2*historyExponent m ≤ crudePrice m := le_max_right _ _
    linarith only [hh₀,historyExponent_nonneg m]
  have h₂ := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have hβ := q.beta
  have hm : ∀ᶠ w : ℝ in 𝓝[>] 0, 24*w ≤ 1/2 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/48))] with w hw
    change w < 1/48 at hw
    linarith only [hw]
  filter_upwards [h₂.eventually (late_survey W φ m hB d hH hc hT hh hδ hu hg),
    h₂.eventually (active_cores (W:=W) (φ:=φ) d hh hB hδ hu hT)] with R h₃ h₄
  filter_upwards [h₃,h₄] with J h₅ h₆
  intro R₀ hR he
  obtain ⟨M,hM⟩ := eventually_atTop.mp he
  obtain ⟨n,_,hn⟩ := h₅
  obtain ⟨f,hf⟩ := Room.uniform_limit W φ m B d.profiles n (by positivity : 0 < β/4)
  have h₇ := scale_charge q (by linarith only [hu]) Reset.heat_rms.choose_spec.1
  filter_upwards [hn f,hf,h₆,h₇,Room.cloud_budget W φ m B,eventually_ge_atTop M,
    Method.meshes hm q.setup,eventually_ge_atTop (2:ℝ)]
    with A ha hb hd hl ht hq ht₀ hu₀ s x y p h hp hy hs hw hi j
  let w : Input := (-A,x,0)
  let k := s.grid.firstFace (-β*A)
  let H := h.cloud k n f
  have hA := s.pos
  have h₈ : -w.1 ≤ 2*A := by linarith only [h.hi,hu₀]
  have h₉ : -A/100 ≤ -β*A := by
    linarith only [hA,mul_le_mul_of_nonneg_right hu hA.le]
  have h₀ : 1 ≤ A := by linarith only [hu₀]
  have h₁ := (Real.exp_pos _).le.trans (h.annular_coupling h₀)
  have he : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  have he₀ := (s.grid.logPoint_mono (Nat.zero_le s.grid.k)).trans_eq he
  have hhq := s.grid.first_spec he₀ he.ge
  have hz : s.Shot (-β*A) := ⟨hhq.1,hhq.2⟩
  have hbefore : s.BeforeShot w (-β*A) (2*R) := fun i hi t h ht =>
    (s.ratio_le w i t _).mpr (terminal_through s hs ht i hi t h le_rfl)
  have hh₁ := ha s hz h hp h₉ hbefore hw
  have hs' : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hp.2.2
    rwa [neg_neg] at hu
  specialize hd s (le_refl A) h
  rw [show -(-A,x,(0:State)).1 = A from neg_neg A] at hd
  have hh₂ : h.Activation k (Real.exp (-β*A)) := hd s le_rfl rfl hs' hz le_rfl hs
  have hj : j ≤ k := s.grid.first_le (hy.le.trans hz.arc.2)
  have hz₀ : h.Activation j (Real.exp (-β*A)) := fun i hi => hh₂ i (hi.trans_le hj)
  have hz₁ : ∀ z ∉ H, h.Rated z j (Real.exp (β/4*A)*w.2.1.2.1) := by
    intro z hZ i hi
    have hp : Cloud.CompactPast s.grid (fun l => h.mask l z) k n f A := by
      exact not_not.mp hZ
    exact hb h z hz.bound hp i (hi.trans_le hj)
  have hs₀ := terminal_through s hs hy
  have hu' : y < -β*(-w.1) := by change y < -β*(- -A); rwa [neg_neg]
  have hresp (l : ℕ) (hl : l < j) :=
    h.heat_rms_raw p.bound p.arc hp hs₀ (by linarith only [hR] : 5*(2*R) < R₀)
      hu' (fun u hu => hM u (hq.trans hu)) hl
      (ht₀ s.grid l (hl.trans_le p.bound))
  have hs₁ : (h.contact p.bound p.arc).S ≤ 1 :=
    h.observation_time p.bound p.arc
  have hfl : (1:ℝ) ≤ ⌊A⌋₊ := by linarith only [Nat.lt_floor_add_one A,hu₀]
  have ht₁ (l : ℕ) (hl : l < j) : s.grid.t (l+1)/(⌊A⌋₊:ℝ)^2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < (⌊A⌋₊:ℝ)^2),one_mul]
    exact (s.grid.unit _ (hl.trans_le p.bound)).trans (one_le_pow₀ hfl)
  have hcharge := p.feedback_bill h hs₁ (mul_nonneg (Real.exp_pos _).le h₁)
    le_rfl (h.measurable_scatter k n f) hz₀ hz₁ (fun l hl => hresp l hl (ht₁ l hl))
  refine hcharge.trans ((add_le_add (hl h₁ h₈ ((Nat.cast_le.mpr p.bound).trans s.grid.count))
    (ht h hi _ p.bound H hh₁)).trans_eq ?_)
  ring



/-- The measured cap controls the constant mode on the entire open
trajectory, with no change of mesh at old scale boundaries. -/
theorem terminal_scalar {x : State} (p : s.Shot y) (h : s.Room (-A,x,0))
    (hr : 0 ≤ R) (hn : 5120*R ≤ A)
    (hq : x.2.1^2 * A ≤ 128) (ht : Through (s.sample x) P (-β*A) (2*R))
    (hy : y < -β*A) :
    let a := h.contact p.bound p.arc
    a.base*|∫ z, Alarm.Kernel.constant a.field z ∂ν₀| ≤ 1/4 := by
  intro a
  let w : Input := (-A,x,0)
  have hw : A ≤ -w.1 := (neg_neg A).ge
  have he := (terminal_through s ht hy) (s.grid.firstFace y) p.bound y p.arc le_rfl
  change |heightAt (s.rolling (-w.1) w.2.1) P (s.grid.firstFace y) y| ≤
    5*(2*R)*(s.rolling (-w.1) w.2.1).i.variance at he
  rw [h.measured_height p.bound p.arc hw,abs_mul,abs_of_pos a.positive] at he
  have hv : (s.rolling (-w.1) w.2.1).i.variance = w.2.1.2.1^2 := by
    rw [← s.fixed_rolling hw]
    exact congrArg (·^2) (values h.pos _ h.inside).2.1
  have hb : a.base ≤ a.S := by
    rw [Contact.base_eq]
    linarith only [Real.add_one_le_exp (-a.S)]
  rw [hv] at he
  refine (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans (he.trans ?_)
  apply le_of_mul_le_mul_right _ s.pos
  change (5*(2*R)*x.2.1^2)*A ≤ 1/4*A
  linarith only [mul_le_mul_of_nonneg_left hq hr,hn,s.pos]

end Shot

open Channel Alarm.OffBall Alarm.Selection Tangent.Radii

/-- All denominators that can occur as coordinates of the terminal
displacement are polynomially bounded away from zero. The last point
itself has no outgoing displacement. -/
theorem terminal_calibration (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (h₁ : OffBall.Clipping W φ 64 B)
    (h₂ : OffBall.Clipping W φ ((crudePrice m+2)+10) B)
    (h₃ : OffBall.Clipping W φ (crudePrice m+2) (B/2))
    (hsc : Screens W φ m 2 B (crudePrice m+13))
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0)),
      (∀ᶠ u in 𝓝 (-A,x,0), s.Room u) → (-A,x,0) ∈ Plate β J A →
      x.2.1^2 * A ≤ 128 → Through (s.sample x) P (-β*A) (2*R) →
      ∀ {y : ℝ} (p : s.Shot y), y < -β*A → 1/(4*A) ≤ |p.denominator h| := by
  have hc' : 0 ≤ crudePrice m := (by linarith only [abs_nonneg m.badRate] :
    0 ≤ |m.badRate|+12).trans (crudePrice_ge m)
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [Reset.availability W φ m hB d h₁ hT hh hδ hu hg,
    Shot.terminal_feedback W φ m hB d h₂ hT hh hδ hu hg,
    ht.eventually (terminal_safe hc' d hh hB hδ hu hT h₃ hsc),
    eventually_ge_atTop (0:ℝ)] with R he hf hs hr
  filter_upwards [he,hf,ht.eventually hs] with J he hf hs
  obtain ⟨R₀,hR,hv⟩ := he
  filter_upwards [hf R₀ hR hv,Room.calibration_budget W φ m B,hs,
    eventually_ge_atTop (4*φ.radius),eventually_ge_atTop (5120*R)] with A hf hb hs hφ hn
  intro s x h hw hp hq hu₀ y p hy
  have heps : h.data.i.ε * φ.radius < 1 / 2 := by
    have hu : h.data.i.ε = Real.exp (-(-(-A))) := record_scale h.pos x
    rw [hu,neg_neg,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [s.pos,hφ,Real.add_one_le_exp A]
  have hs' : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hp.2.2
    rwa [neg_neg] at hu
  have hj : s.grid.firstFace y ≤ s.grid.firstFace (-β*A) := by
    have he : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
    have ht₀ := (s.grid.logPoint_mono (Nat.zero_le s.grid.k)).trans_eq he
    exact s.grid.first_le (hy.le.trans (s.grid.first_spec ht₀ he.ge).2.2)
  have ht₁ := hb h heps _ p.bound (hs h hs' hu₀ _ hj)
  have hC := p.calibrated h (h.observation_time p.bound p.arc) le_rfl
    (p.terminal_scalar h hr hn hq hu₀ hy) (hf p h hp hy hu₀ hw heps) ht₁
  have h₀ : 1 ≤ A := by linarith only [s.large]
  rw [p.denominator_eq h (((h.annular_weight h₀).trans hC.1).trans (neg_le_abs _))]
  refine le_trans ?_ (hC.1.trans (neg_le_abs _))
  have hg := (Real.exp_pos _).trans_le (h.annular_coupling h₀)
  have hlow : 1 ≤ x.2.1*Real.sqrt A :=
    (show (1:ℝ) ≤ Real.pi by linarith only [Real.two_le_pi]).trans hs'.strength.1
  have hlow' := hlow.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_iff.mpr ⟨s.pos.le, by nlinarith only [h₀]⟩ : Real.sqrt A ≤ A) hg.le)
  rw [div_le_iff₀ (by linarith only [h₀] : 0 < 4*A)]
  change 1 ≤ x.2.1/4*(4*A)
  linarith only [hlow']

namespace FlatBoard

theorem terminal_before {θ D₀ : ℝ} {h : s.Room w} (b : FlatBoard h θ D₀)
    {j : ℕ} (hj : j < b.grid.part.count) : b.grid.atTime j < -β*A := by
  have hp := mul_pos b.grid.fit.power (Real.log_pos b.grid.fit.positive)
  have ht : b.grid.atTime j < b.grid.atTime (j+1) := by
    rw [FlatGrid.atTime, FlatGrid.atTime,min_eq_left hj.le,min_eq_left
      (show j+1 ≤ b.grid.part.count from hj)]
    linarith only [hp,(b.grid.part.widths j hj).1]
  exact ht.trans_le (b.grid.interval _).2

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
