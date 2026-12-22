import Critical.SpatialRestartOrbitShell
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotFrostChillInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
private theorem frost_local_time {s t : ℝ} {hs : 0 < s} {ht : 0 < t} {f : H}
    {x : UnitTorus} {r κ D : ℝ} (he : s = t) (h : Board.LocalLeg hs f x r κ D) :
    Board.LocalLeg ht f x r κ D := by
  cases he
  exact h

/-- Removing the earlier heat from the free returned columns preserves
exponential localization of their difference. -/
theorem twin_frostExit (q : Plan β) :
    ∃ C κ γ : ℝ, 0 ≤ C ∧ 0 < κ ∧ 0 < γ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {i l : ℕ} (hi : i ≤ s.grid.k) (hl : l ≤ s.grid.k)
      {u t : ℝ} (hu : u ∈ s.grid.arc i) (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t →
      ∀ {x y : UnitTorus} {R : ℝ}, 0 ≤ R → dist x y ≤ R/240 →
      ∀ {z z' : ℕ → Ω},
      (∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) x) →
        s.potentialAt l w z (v:H) = s.potentialAt l w z' (v:H)) →
      let a := h.contact hl ht
      let b := h.contact hi hu
      128*b.S ≤ a.S →
      Board.LocalLeg (warm_pos b.positive) (frostExit a b y z - frostExit a b y z')
        y (Real.exp t) κ (C*Real.exp (-(γ*(R/Real.exp t)))/b.S^2) := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨C,γ,hC,hγ,hf⟩ := frost_twin_columns q
  obtain ⟨D,η,hD,hη,hp⟩ := Alarm.frost_shell q.beta hc
  obtain ⟨T,κ,hT,hκ,hk⟩ := shifted_free (half_pos hη)
  refine ⟨T*(2*D+C),κ,γ/2,by positivity,hκ,by positivity,?_⟩
  intro Ω _ P W φ B A m s w h i l hi hl u t hu ht hs x y R hR hx z z' he a b hba
  have hy : a.S = Real.exp t^2 := by change time (-t) = _;rw [time,neg_neg]
  have hb : b.S = Real.exp u^2 := by change time (-u) = _;rw [time,neg_neg]
  let E := Real.exp (-(γ/2*(R/Real.exp t)))
  have he' : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  let v (z : ℕ → Ω) := a.G z (frostPulse a y)
  have h₁ (z : ℕ → Ω) : Alarm.Thermal.Profile (v z) y (Real.exp t) (D/radiusTime t) η := by
    have hu : a.S ≤ 1 := hy.trans_le (pow_le_one₀ (Real.exp_pos _).le hs.1)
    have h₀ := hp (Real.exp_pos _) hs.1 hs.2 (show 0 < a.S/512 by have := a.positive; positivity) (by rw [hy])
      h.cube (a.medium h.cube z rfl hy) (h.prior_prepared hl ht (Real.exp_pos _) hy z)
        a.base_pos (hy.symm.trans_le (Tangent.Reading.base_lower a hu)) y
    rw [show D/radiusTime t = D*(Real.exp t)⁻¹^2 by rw [div_eq_mul_inv, inv_pow]; rfl]
    refine ⟨h₀.2.1,?_⟩
    intro R hR
    obtain ⟨u,hu,hu'⟩ := h₀.2.2 R hR
    exact close_of_inside (show Inside (u : UnitTorusL2) y (R*Real.exp t) from hu) hu'
  have h₂ : ‖v z - v z'‖ ≤ C/radiusTime t * E^2 := by
    refine (hf h hl ht hs hR hx he).trans_eq ?_
    unfold E
    rw [sq (Real.exp (-(γ/2*(R/Real.exp t)))),←Real.exp_add,
      show -(γ/2*(R/Real.exp t)) + -(γ/2*(R/Real.exp t)) = -(γ*(R/Real.exp t)) by ring,
      inv_pow,div_eq_mul_inv C]
    rfl
  have hh := (h₁ z).twin_sub (h₁ z') (Real.exp_pos _).le he'
    (div_nonneg hC.le (by unfold radiusTime;positivity)) h₂
  rw [show (2*(D/radiusTime t)+C/radiusTime t)*E = (2*D+C)*E/radiusTime t by ring] at hh
  have hh' : 4*radiusTime u ≤ radiusTime t := by
    rw [hy,hb] at hba
    exact (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 128) (sq_nonneg _)).trans hba
  have h₃ := hk hs hh' h.cube hh
  rw [←mul_assoc T] at h₃
  rw [frostExit_eq a b rfl,frostExit_eq a b rfl,
    show -a.s = t from neg_neg _,show -b.s = u from neg_neg _]
  have h₄ : radiusTime u = b.S := by rw [hb];rfl
  have hp' : 0 < b.S/16 := warm_pos b.positive
  have he' := frost_local_time (ht := hp') (congrArg (· / 16) h₄) h₃
  rw [h₄] at he'
  rw [frostFree,frostFree,sub_sub_sub_cancel_left]
  rw [Alarm.Thermal.free,Alarm.Thermal.free,sub_sub_sub_cancel_left] at he'
  exact he'
end Room
end Gauge
end Critical.Shield.Method.Vary

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotFrostLensInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem frost_twin_patch (q : Plan β) :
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
      ‖returned a b z (frostPulse a x) - frostExit a b x z‖ ≤
        C*A/b.S^2*Real.exp (-(γ*A^2)) := by
  obtain ⟨C,γ,hC,hγ,hf⟩ := frost_legs q
  let L := |q.setup.loss.K*q.setup.M|
  refine ⟨L*C,γ,by unfold L; positivity,hγ,?_⟩
  intro Ω _ P W φ B A m s w h i l hi hl u t hu ht hs x z hv a b hb
  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos _
  have hy : a.S = r^2 := by change time (-t) = r^2;rw [time,neg_neg]
  have hclose := (hf h hl ht hs z x).2
  rw [show Real.sqrt (h.contact hl ht).S = r by change Real.sqrt a.S = r; rw [hy,Real.sqrt_sq hr.le]] at hclose
  obtain ⟨g,hg,hg'⟩ := hclose
  have he := hv.response (f:=a.G z (frostPulse a x)) hi hg
  rw [h.potential,h.potential] at he
  rw [returned_frostExit,sub_right_comm,sub_self,zero_sub,norm_neg]
  have ha := s.pos
  have hL : 0 ≤ L := abs_nonneg _
  have hn := b.positive
  have hd : Shot.price s i l ≤ L*A/b.S := patch_price h (hi.trans hl) hu hl
  refine he.trans ((mul_le_mul hd hg' (norm_nonneg _) (by positivity)).trans ?_)
  have hh : C/a.S ≤ C/b.S := div_le_div_of_nonneg_left hC.le hn hb
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
    (Real.exp_pos _).le) (show 0 ≤ L*A/b.S by positivity)).trans_eq ?_
  ring

theorem chosen_frost_pulse_legs (q : Plan β) :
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
      128*b.S ≤ a.S →
      (∀ y z, Board.LocalLeg (warm_pos b.positive)
        (frostExit a b y z) y (Real.exp t) κ (C/b.S^2)) ∧
      ∀ {x y : UnitTorus} {R : ℝ}, 0 ≤ R → dist x y ≤ R/240 →
      ∀ {z z' : ℕ → Ω},
      (∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) x) →
        s.potentialAt l w z (v:H) = s.potentialAt l w z' (v:H)) →
      Board.LocalLeg (warm_pos b.positive) (frostExit a b y z - frostExit a b y z')
        y (Real.exp t) κ (C/b.S^2*Real.exp (-(κ/3000*(R/Real.exp t)))) := by
  obtain ⟨C,κ,γ,hC,hκ,hγ,hp⟩ := twin_frostExit q
  obtain ⟨D,η,hD,hη,hq⟩ := Shot.frostExit_price q.beta (by unfold heatCost; positivity : 0 ≤ heatCost)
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
structure FrostLensCharges (q : Plan β) where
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
      Alarm.Thermal.Slender t → ∀ z x, FrostLeg (h.contact hl ht) z x A T ε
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
      ‖returned a b z (frostPulse a x) - frostExit a b x z‖ ≤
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
      128*b.S ≤ a.S →
      (∀ y z, Board.LocalLeg (warm_pos b.positive)
        (frostExit a b y z) y (Real.exp t) κ (L/b.S^2)) ∧
      ∀ {x y : UnitTorus} {R : ℝ}, 0 ≤ R → dist x y ≤ R/240 →
      ∀ {z z' : ℕ → Ω},
      (∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) x) →
        s.potentialAt l w z (v:H) = s.potentialAt l w z' (v:H)) →
      Board.LocalLeg (warm_pos b.positive) (frostExit a b y z - frostExit a b y z')
        y (Real.exp t) κ (L/b.S^2*Real.exp (-(κ/3000*(R/Real.exp t))))

theorem frost_lens_charges (q : Plan β) : Nonempty (FrostLensCharges q) := by
  obtain ⟨D,γ,hD,hγ,hp⟩ := frost_twin_patch q
  obtain ⟨T,ε,hT,hε,ht⟩ := frost_legs q
  obtain ⟨L,κ,hL,hκ,hl⟩ := chosen_frost_pulse_legs q
  exact ⟨⟨D,γ,T,ε,L,κ,hD,hγ,hT,hε,hL,hκ,ht,hp,hl⟩⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
