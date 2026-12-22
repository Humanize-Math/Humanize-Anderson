import Critical.AnnulusRateDecay

/-! The quantitative remainder in T:dcal for the physical constant shift. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularRateAsymptoticBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 330000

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

local instance annularRateAsymptoticSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularRateAsymptoticBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open Tangent.Cylindrical.Local

open scoped ScoreNoise





open OffBall

theorem constant_asymptotic (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hc : Clipping W φ ((crudePrice m+2)+10) B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ R₀ : ℝ, 10*R < R₀ →
    (∀ᶠ M in atTop, Reset.Available W φ m B (2*J) R₀ M) →
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {y : ℝ} (p : s.Shot y) (h : s.Room w),
      w ∈ Plate β J A → y ≤ -A/100 → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      (∀ᶠ u in 𝓝 w, s.Room u) → h.data.i.ε * φ.radius < 1 / 2 →
      (ν₀).real (h.safe (s.grid.firstFace y))ᶜ ≤ Real.exp (-(crudePrice m+2)*A) →
      let a := h.contact p.bound p.arc
      |p.calibration h + w.2.1.2.1 * a.responseEnergy (ν₀)| ≤
        w.2.1.2.1 * Real.exp (-(β/16*A)) := by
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
    h₂.eventually (late_activation W φ m hB d hT hh hδ hu hg)] with R h₃ h₄
  filter_upwards [h₃,h₄] with J h₅ h₆
  intro R₀ hR he
  obtain ⟨M,hM⟩ := eventually_atTop.mp he
  obtain ⟨n,_,hn⟩ := h₅
  obtain ⟨f,hf⟩ := Room.uniform_limit W φ m B d.profiles n (by positivity : 0 < β/8)
  have h₇ := scale_decay q (by linarith only [hu]) Reset.heat_rms.choose_spec.1
  filter_upwards [hn f,hf,h₆,h₇,Room.cloud_decay W φ m B,eventually_ge_atTop M,
    Method.meshes hm q.setup,eventually_ge_atTop (2:ℝ),eventually_ge_atTop (32/β)]
    with A ha hb hd hl ht hq ht₀ hu₀ h₁₀ s w y p h hp hy hs hw hi hsafe a
  let j := s.grid.firstFace y
  let k := s.grid.firstFace (-A/100)
  let H := h.cloud k n f
  have hA := s.pos
  have h₈ : -w.1 ≤ 2*A := by linarith only [h.hi,hu₀]
  have h₉ : -A/100 < -β*(-w.1) := by
    linarith only [hA,mul_le_mul_of_nonneg_right hu hA.le,mul_le_mul_of_nonneg_left h₈ hβ.le]
  have h₀ : 1 ≤ A := by linarith only [hu₀]
  have h₁ := (Real.exp_pos _).le.trans (h.annular_coupling h₀)
  have hz : s.Shot (-A/100) := p.discounted_shot hu le_rfl (by linarith only [hA]) hy
  have hbefore : s.BeforeShot w (-A/100) (2*R) := fun i hi t h ht =>
    (s.ratio_le w i t _).mpr (hs i hi t h ht.le)
  have hh₁ := ha s hz h hp le_rfl hbefore hw
  have hh₂ := hd s hz h hp hbefore hw (h.before_cells h₉.le)
  have hj : j ≤ k := s.grid.first_le (hy.trans hz.arc.2)
  have hz₀ : h.Activation j (Real.exp (-β*A)) := fun i hi => hh₂ i (hi.trans_le hj)
  have hz₁ : ∀ z ∉ H, h.Rated z j (Real.exp (β/8*A)*w.2.1.2.1) := by
    intro z hZ i hi
    have hp : Cloud.CompactPast s.grid (fun l => h.mask l z) k n f A := by
      exact not_not.mp hZ
    exact hb h z hz.bound hp i (hi.trans_le hj)
  have hs₀ : Through (s.rolling (-w.1) w.2.1) P y (2*R) := fun i hi t ht ht' =>
    hs i hi t ht (ht'.trans hy)
  have hresp (l : ℕ) (hl : l < j) :=
    h.heat_rms_raw p.bound p.arc hp hs₀ (by linarith only [hR] : 5*(2*R) < R₀)
      (hy.trans_lt h₉) (fun u hu => hM u (hq.trans hu)) hl
      (ht₀ s.grid l (hl.trans_le p.bound))
  have hs₁ : (h.contact p.bound p.arc).S ≤ 1 :=
    under (hy.trans (by linarith only [hA]))
  have hfl : (1:ℝ) ≤ ⌊A⌋₊ := by linarith only [Nat.lt_floor_add_one A,hu₀]
  have ht₁ (l : ℕ) (hl : l < j) : s.grid.t (l+1)/(⌊A⌋₊:ℝ)^2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < (⌊A⌋₊:ℝ)^2),one_mul]
    exact (s.grid.unit _ (hl.trans_le p.bound)).trans (one_le_pow₀ hfl)
  have hcharge := p.feedback_bill h hs₁ (mul_nonneg (Real.exp_pos _).le h₁)
    le_rfl (h.measurable_scatter k n f) hz₀ hz₁ (fun l hl => hresp l hl (ht₁ l hl))
  have hf := hcharge.trans (add_le_add (hl h₁ h₈ ((Nat.cast_le.mpr p.bound).trans s.grid.count))
    (ht h hi _ p.bound H hh₁))
  have he₀ := (p.calibration_error h hs₁ le_rfl).trans (ht h hi _ p.bound _ hsafe)
  have he₁ : Real.exp (-A) ≤ Real.exp (-(β/8*A)) := by
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hu hA.le,hA])
  have he₂ : 3 * Real.exp (-(β/8*A)) ≤ Real.exp (-(β/16*A)) := by
    rw [div_le_iff₀ hβ] at h₁₀
    have hh : 3 ≤ Real.exp (β/16*A) := by
      linarith only [Real.add_one_le_exp (β/16*A),h₁₀]
    exact (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add];congr 1;ring)
  have he₃ := mul_le_mul_of_nonneg_left he₁ h₁
  have he₄ := mul_le_mul_of_nonneg_left he₂ h₁
  have he₅ := mul_nonneg h₁ (Real.exp_pos (-(β/8*A))).le
  apply abs_le.mpr
  unfold a
  constructor <;> linarith only [abs_le.mp hf,abs_le.mp he₀,he₃,he₄,he₅]

end Shot
end Gauge
end Critical.Shield.Method.Vary
