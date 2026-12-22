import Critical.TransitArcOutputDensity

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcOutputTailInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


open Tangent LinearFlow LinearFlow.Meter TwoLoop.Physical Strip Alarm.OffBall
local notation "t₀" => radiusTime y
local notation "m₀" => refSum (radiusTime y) (kinetic (Prod.fst (Prod.snd w))) (0:Grid 4)
variable {n : ℕ}


theorem outputDensity_center (hn : 0 < n) {H : ℝ} (hb : ∀ (u : Cubes n) (z), |p.outputDensity h u z| ≤ H)
    (z : ℕ → Ω) :
    (p.outputSquare h z - ∫ b, p.outputSquare h b ∂ν₀) / outputScale β A (a₀).S =
      ∑ u : Cubes n, (p.outputDensity h u z - ∫ b, p.outputDensity h u b ∂ν₀) := by
  have hi (u : Cubes n) : Integrable (p.outputDensity h u) ν₀ :=
    (integrable_const H).mono' (p.outputDensity_meas h u).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb u x))
  rw [Finset.sum_sub_distrib,← integral_finset_sum _ (fun u _ => hi u)]
  simp_rw [p.outputDensity_sum h hn]
  rw [integral_div,sub_div]

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem output_tail (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {y : ℝ}
      (p : s.Shot y) (h : s.Room w), A ≤ -w.1 → -A/100 ≤ y → y ≤ -3 →
      (ν₀).real {z | 2*slotConst (β/2)*A^30*radiusTime y <
        |p.outputSquare h z - ∫ b, p.outputSquare h b ∂ν₀|} ≤ 4*Real.exp (-(64*A)) := by
  let C := 195^2*slotConst (β/2)
  have hc : 0 < C := mul_pos (by norm_num) (slotConst_pos (half_pos q.beta))
  filter_upwards [eventually_ge_atTop (32:ℝ),eventually_ge_atTop φ.radius,
    eventually_ge_atTop m.dependency,eventually_ge_atTop m.d.φ.radius,
    Strip.threshold C hc.le, iso_decay W φ m B,
    late_tile (W:=W) (φ:=φ) (m:=m) (B:=B) 1] with A ha hf hd hφ hc' hr hl
  intro s w y p h hw hy hy'
  let j := s.grid.firstFace y
  let t := (h.contact p.bound p.arc).S
  have ht : 0 < t := (h.contact p.bound p.arc).positive
  obtain ⟨k,hk,_⟩ := hl p hy
  have hj : j < s.grid.k := by rw [show j = _ from hk];exact p.inside hk
  have ht' : t ≤ 1 := h.shot_unit hj p.arc
  have he : Real.exp (-A) ≤ t := by
    rw [show t = _ from p.contact_exp h]
    exact Real.exp_le_exp.mpr (by linarith only [hy,ha])
  have hπ : 2*Real.pi*Real.sqrt t ≤ 1 := by
    have hh : t = Real.exp y ^ 2 := by rw [show t = _ from p.contact_exp h,sq,← Real.exp_add,two_mul]
    rw [hh,Real.sqrt_sq (Real.exp_pos _).le]
    have he' : Real.exp y ≤ (1:ℝ)/8 := by
      apply (Real.exp_le_exp.mpr hy').trans
      rw [Real.exp_neg,← one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      rw [show (3:ℝ) = 1+1+1 by norm_num,Real.exp_add,Real.exp_add]
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
        (by linarith only [Real.add_one_le_exp 1] : 2 ≤ Real.exp 1) 3]
    linarith only [mul_le_mul Real.pi_le_four he' (Real.exp_pos _).le (by norm_num)]
  obtain ⟨U,hu,hu',hv⟩ := hr h hj p.arc hπ
  have hu₁ : U ≤ t := hu'.trans ((Real.exp_le_exp.mpr (by linarith only [ha])).trans he)
  obtain ⟨n,b,hn,hq,hN,hM,hR,hb⟩ := p.slot_geometry h hj ha hf hd hφ hw hy
  have hH := p.outputDensity_bound h hj hu hu₁ hv hn hq
  have hdiff := p.outputDensity_difference h hj hu hu₁ hv hn hq
  obtain ⟨c,G,hi,hg,hh,hl',hme⟩ := Strip.colors W φ m h.data.i s.grid hj hn hR hb
    (p.outputDensity h) (p.outputDensity_meas h) hH hdiff
  obtain ⟨hm,hk'⟩ := hc' he ht' hu' hM hN
  have hcount : (Fintype.card (Cubes n):ℝ) ≤ ((n:ℝ)^2)^2 :=
    le_of_eq (by rw [cubesize,← pow_mul])
  have hs : 0 < C*A^4*t := by positivity
  have hs' := bounded_sum (by linarith only [ha] : 1 ≤ A) hs (sq_nonneg (n:ℝ)) hcount hm
    c (p.outputDensity h) G hi hg hh hl' hme (fun z => (p.outputSquare h z - ∫ b, p.outputSquare h b ∂ν₀) /
      outputScale β A (h.contact p.bound p.arc).S) (p.outputDensity_center h hn hH)
  apply le_trans _ hs'
  refine measureReal_mono ?_
  intro z hz
  have hp := slotConst_pos (half_pos q.beta)
  have he' : 0 < outputScale β A t := by unfold outputScale; positivity
  apply lt_of_le_of_lt hk'
  rw [abs_div,abs_of_pos he',lt_div_iff₀ he']
  change 2*slotConst (β/2)*A^30*radiusTime y < _ at hz
  rw [← p.scan_time h] at hz
  exact lt_of_eq_of_lt (by unfold outputScale t; ring) hz

end Gauge.Shot
end Critical.Shield.Method.Vary
