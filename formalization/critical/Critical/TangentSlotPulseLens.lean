import Critical.TangentSlotPulseChill
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPulseLensInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
namespace Room
open Shot Shot.Backheat



open RealAxis.HeatSymbol
local notation "H" => UnitTorusL2



open Alarm.Thermal


theorem pulse_twin_patch (q : Plan β) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {i l : ℕ} (hi : i ≤ l) (hl : l ≤ s.grid.k)
      {u t : ℝ} (hu : u ∈ s.grid.arc i) (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t →
      ∀ {x : UnitTorus} {z : ℕ → Ω}, Board.Rest h i l x (A^2*Real.exp t) z →
      let a := h.contact hl ht
      let b := h.contact (hi.trans hl) hu
      b.S ≤ a.S →
      ‖returned a b z (normalPulse a x) - chilled a b x z‖ ≤
        C*A/b.S^2*Real.exp (-(γ*A^2)) := by
  obtain ⟨C,γ,hC,hγ,hf⟩ := warm_legs q
  let L := |q.setup.loss.K*q.setup.M|
  refine ⟨L*C,γ,by unfold L; positivity,hγ,?_⟩
  intro Ω _ P W φ B A m s w h i l hi hl u t hu ht hs x z hv a b hb
  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos _
  have hy : a.S = r^2 := by change time (-t) = r^2;rw [time,neg_neg]
  have hclose := (hf h hl ht hs z x).2
  rw [show Real.sqrt (h.contact hl ht).S = r by change Real.sqrt a.S = r; rw [hy,Real.sqrt_sq hr.le]] at hclose
  obtain ⟨g,hg,hg'⟩ := hclose
  have he := hv.response (f:=a.G z (normalPulse a x)) hi hg
  rw [h.potential,h.potential] at he
  rw [returned_chilled,sub_right_comm,sub_self,zero_sub,norm_neg]
  have ha := s.pos
  have hL : 0 ≤ L := abs_nonneg _
  have hn := b.positive
  have hd : Shot.price s i l ≤ L*A/b.S := patch_price h (hi.trans hl) hu hl
  refine he.trans ((mul_le_mul hd hg' (norm_nonneg _) (by positivity)).trans ?_)
  have hh : C/a.S ≤ C/b.S := div_le_div_of_nonneg_left hC.le hn hb
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
    (Real.exp_pos _).le) (show 0 ≤ L*A/b.S by positivity)).trans_eq ?_
  ring

theorem chosen_pulse_legs (q : Plan β) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {i l : ℕ} (hi : i ≤ s.grid.k) (hl : l ≤ s.grid.k)
      {u t : ℝ} (hu : u ∈ s.grid.arc i) (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t →
      let a := h.contact hl ht
      let b := h.contact hi hu
      4*b.S ≤ a.S →
      (∀ y z, Board.LocalLeg (warm_pos b.positive)
        (chilled a b y z) y (Real.exp t) κ (C/b.S^2)) ∧
      ∀ {x y : UnitTorus} {R : ℝ}, 0 ≤ R → dist x y ≤ R/240 →
      ∀ {z z' : ℕ → Ω},
      (∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) x) →
        s.potentialAt l w z (v:H) = s.potentialAt l w z' (v:H)) →
      Board.LocalLeg (warm_pos b.positive) (chilled a b y z - chilled a b y z')
        y (Real.exp t) κ (C/b.S^2*Real.exp (-(κ/3000*(R/Real.exp t)))) := by
  obtain ⟨C,κ,γ,hC,hκ,hγ,hp⟩ := twin_chilled q
  obtain ⟨D,η,hD,hη,hq⟩ := Shot.chilled_price q.beta (by unfold heatCost; positivity : 0 ≤ heatCost)
  let c := min κ (min γ η)
  refine ⟨C+D,c,by positivity,by unfold c;positivity,?_⟩
  intro Ω _ P W φ B A m s w h i l hi hl u t hu ht hs a b hba
  have hr := Real.exp_pos t
  have he : a.S = Real.exp t^2 := by change time (-t) = _;rw [time,neg_neg]
  constructor
  · intro y z
    have hg : Slender (-a.s) := by change Slender (-(-t));rwa [neg_neg]
    have hv : Decay.Prepared (a.b.V z) (Real.exp (-a.s)) heatCost := by
      change Decay.Prepared (a.b.V z) (Real.exp (-(-t))) heatCost
      rw [neg_neg]
      exact h.prior_prepared hl ht hr he z
    have hf := hq a b h.cube rfl rfl hg hba z hv y
    rw [show -a.s = t from neg_neg _] at hf
    exact trim_leg hr hs.1 ((min_le_right _ _).trans (min_le_right _ _))
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left hC) (sq_nonneg _)) hf
  intro x y R hR hx z z' hz
  refine trim_leg hr hs.1 (min_le_left _ _) ?_ (hp h hi hl hu ht hs hR hx hz hba)
  rw [mul_div_right_comm]
  have hc : c/3000 ≤ γ := by
    have hcc : c ≤ γ := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  exact mul_le_mul (div_le_div_of_nonneg_right (le_add_of_nonneg_right hD) (sq_nonneg _))
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc (by positivity))))
    (by positivity) (by positivity)

/-- Simultaneous constants for all real contact times and all the earlier
radii from which the two heat tests can be recovered. -/
structure PulseLensCharges (q : Plan β) where
  D : ℝ
  γ : ℝ
  T : ℝ
  ε : ℝ
  L : ℝ
  κ : ℝ
  hD : 0 ≤ D
  hγ : 0 < γ
  hT : 0 < T
  hε : 0 < ε
  hL : 0 ≤ L
  hκ : 0 < κ
  shell : ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t → ∀ z x, WarmLeg (h.contact hl ht) z x A T ε
  patch : ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {i l : ℕ} (hi : i ≤ l) (hl : l ≤ s.grid.k)
      {u t : ℝ} (hu : u ∈ s.grid.arc i) (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t →
      ∀ {x : UnitTorus} {z : ℕ → Ω}, Board.Rest h i l x (A^2*Real.exp t) z →
      let a := h.contact hl ht
      let b := h.contact (hi.trans hl) hu
      b.S ≤ a.S →
      ‖returned a b z (normalPulse a x) - chilled a b x z‖ ≤
        D*A/b.S^2*Real.exp (-(γ*A^2))
  legs : ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {i l : ℕ} (hi : i ≤ s.grid.k) (hl : l ≤ s.grid.k)
      {u t : ℝ} (hu : u ∈ s.grid.arc i) (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t →
      let a := h.contact hl ht
      let b := h.contact hi hu
      4*b.S ≤ a.S →
      (∀ y z, Board.LocalLeg (warm_pos b.positive)
        (chilled a b y z) y (Real.exp t) κ (L/b.S^2)) ∧
      ∀ {x y : UnitTorus} {R : ℝ}, 0 ≤ R → dist x y ≤ R/240 →
      ∀ {z z' : ℕ → Ω},
      (∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) x) →
        s.potentialAt l w z (v:H) = s.potentialAt l w z' (v:H)) →
      Board.LocalLeg (warm_pos b.positive) (chilled a b y z - chilled a b y z')
        y (Real.exp t) κ (L/b.S^2*Real.exp (-(κ/3000*(R/Real.exp t))))

theorem pulse_lens_charges (q : Plan β) : Nonempty (PulseLensCharges q) := by
  obtain ⟨D,γ,hD,hγ,hp⟩ := pulse_twin_patch q
  obtain ⟨T,ε,hT,hε,ht⟩ := warm_legs q
  obtain ⟨L,κ,hL,hκ,hl⟩ := chosen_pulse_legs q
  exact ⟨⟨D,γ,T,ε,L,κ,hD,hγ,hT,hε,hL,hκ,ht,hp,hl⟩⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
