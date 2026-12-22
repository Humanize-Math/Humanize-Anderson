import Critical.TransitHeatReach

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatImpactInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Shot.Backheat

private theorem scale_impact {X C ε η H T Z : ℝ} {d : ℕ}
    (h : Envelope m A d K η C ε X) (v : Input) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (hH : 0 ≤ H) (hT : 0 ≤ T) (hZ : 0 ≤ Z) :
    (1+rowGain m A d C ε)^n*(compressionCost K β A η Z v +
      t*(X^7*(H+Real.exp (-η*A)*(T+Z)))) ≤
      X^(6*n+7)*(‖kinetic v.2.1‖+t*H+Real.exp (-η*A)*(T+2*Z)) := by
  have hA := zero_le_one.trans h.length
  have hg : 0 ≤ 1+rowGain m A d C ε :=
    add_nonneg zero_le_one (rowGain_nonneg _ _ h.preimage hA)
  have hp : 0 ≤ compressionCost K β A η Z v := by
    unfold compressionCost
    positivity
  have hx : 0 ≤ X := by linarith only [h.large]
  rw [pow_add,pow_mul,mul_assoc]
  refine mul_le_mul (pow_le_pow_left₀ hg h.gain n) ?_ (by positivity) (by positivity)
  have h₁ := mul_le_mul_of_nonneg_right hu
    (show 0 ≤ X^7*Real.exp (-η*A)*(T+Z) by positivity)
  linarith only [h₁,h.compression v hZ]

namespace Room

variable (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < j)
    (z : ℕ → Ω) (v : Input) (V : ℕ → UnitTorusOperator)
local notation "d₀" => h.faceContact (hi.trans hj)
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)



/-- The selected common face also controls the entire active mask
contribution to the last insertion, including the final complete layer. -/
theorem mask_impact {d n k l : ℕ} {η C ε Z b D κ : ℝ}
    (he : 0 ≤ ε) (hb : 0 ≤ b) (hp : PreparedWindow s d (n+1) b K η C ε D κ l)
    (hk : j ≤ k) (hD : t₀ ≤ A^d*t₁)
    (hs : Cloud.CompactPast s.grid (fun l => h.mask l z) k n d A)
    (x : UnitTorus) (hv : h.Vacant z x (A^2*Real.sqrt t₀) (t₁/8) i (j+1))
    (hc : h.Follows z v V i (j+1)) (hZ : ∀ l ∈ Finset.Icc i (j+1), ‖V l‖ ≤ Z) :
    h.ActiveMajor z v V x (aperture A (n+1)*Real.sqrt t₀) i (j+1)
      (fun _ => responseGain m*((A^(d+2))^(6*n+7) * h.fixedCost hj hi z v V x η Z)) := by
  have h₀ := hZ i (Finset.mem_Icc.mpr ⟨le_rfl,hi.le.trans (Nat.le_succ _)⟩)
  have hz : 0 ≤ Z := (norm_nonneg _).trans h₀
  let T := sandwich (d₀) z v.2.1 (V i)
  let H := Real.sqrt (localEnergy (warm_pos (s.grid.pos (i+1))) T x (24*(A^2*Real.sqrt t₀)))
  let X := A^(d+2)
  have hx : 0 ≤ X := pow_nonneg s.pos.le _
  have h₁ : 0 ≤ H := Real.sqrt_nonneg _
  let Y := X^7*(H+Real.exp (-η*A)*(‖T‖+Z))
  have h₂ : 0 ≤ Y := by unfold Y; positivity
  have h₃ : 0 ≤ compressionCost K β A η Z v := by
    unfold compressionCost
    positivity
  obtain ⟨I,hI,hI',ho⟩ := h.near_layers hj z x hk hD hs
  intro a ha
  have hh : 0 ≤ h.fixedCost hj hi z v V x η Z := by
    have := s.grid.pos (j+1)
    unfold fixedCost
    dsimp only
    positivity
  refine ⟨mul_nonneg (responseGain_nonneg _) (mul_nonneg (pow_nonneg hx _) hh),?_⟩
  intro u hu hu'
  obtain ⟨ia,aj⟩ := Finset.mem_Ico.mp ha
  have ha' : a ≤ j := Nat.le_of_lt_succ aj
  have hu₀ : aperture A (n+1) ≤ A^2 := by
    unfold aperture
    exact div_le_self (sq_nonneg _) (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) n])
  have hw : t₁/8 ≤ s.grid.t (a+1)/(⌊A⌋₊:ℝ)^2 :=
    le_of_not_gt fun h' => hu' (hv a ha h' u (hu.trans (add_le_add
      (mul_le_mul_of_nonneg_right hu₀ (Real.sqrt_nonneg _)) le_rfl)))
  have ht : A*t₁ ≤ s.grid.t (a+1) := by
    have hq : A ≤ (⌊A⌋₊:ℝ)^2/8 := by
      nlinarith only [s.large,(Nat.lt_floor_add_one A).le,sq_nonneg ((⌊A⌋₊:ℝ)-8)]
    have hw' := (le_div_iff₀ (sq_pos_of_pos s.rolling_good.2.1.1)).mp hw
    linarith only [hw',mul_le_mul_of_nonneg_right hq (s.grid.pos (i+1)).le]
  have hi' : i < a := by
    refine lt_of_le_of_ne ia ?_
    rintro rfl
    exact (not_lt.mpr ht) (lt_mul_of_one_lt_left (s.grid.pos _) (by linarith only [s.large]))
  refine h.local_sensor z v (V a) (mul_nonneg (pow_nonneg hx _) hh) u ?_
  intro r hr
  have hl' : dist r x ≤ 2*aperture A (n+1)*Real.sqrt t₀ := by
    have hq := Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ ha') hj)
    have ha'' := mul_le_mul_of_nonneg_right hp.length (Real.sqrt_nonneg t₀)
    linarith only [hr,hu,hq,ha'',dist_triangle r u x,Real.sqrt_nonneg t₀]
  refine le_trans ?_ (scale_impact hp.drift v n (s.grid.pos _).le (s.grid.unit _ hj)
    h₁ (norm_nonneg T) hz)
  refine h.reach hj hi' ha' ht hp.length z x
    (fun l hl => hv l (Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hl).1,(Finset.mem_Ico.mp hl).2.trans (Nat.lt_succ_self j)⟩))
    hI hI' ho v V r hl'
    (add_nonneg h₃ (mul_nonneg (s.grid.pos _).le h₂))
    (rowGain_nonneg m d hp.drift.preimage s.pos.le) ?_
  intro r hil hlj htl y R hy hV U hU hM
  have hl := hlj.trans_lt hj
  have h₄ := hZ r (Finset.mem_Icc.mpr ⟨hil.le,hlj.trans (Nat.le_succ _)⟩)
  have h₅ : ‖V r-V i‖ ≤ 2*Z :=
    (norm_sub_le _ _).trans ((add_le_add h₄ h₀).trans_eq (two_mul _).symm)
  have hτ := s.grid.increasing (Nat.succ_le_succ hlj) hj
  have hG := h.single_local hl hil z v V hp he hb hU hz (hτ.trans hD) htl h₅ y x hy hV
    hM (h.charges z v V hc hil.le (hlj.trans (Nat.le_succ _)))
  have hL : ‖h.sensorInserted hl z v (V r) y‖ ≤ t₀*Y + rowGain m A d C ε * U :=
    hG.trans (add_le_add (mul_le_mul_of_nonneg_right hτ h₂) le_rfl)
  have hP : compressionCost K β A η ‖V r‖ v ≤ compressionCost K β A η Z v :=
    add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₄) (Real.exp_pos _).le) le_rfl
  have hE := (norm_add_le (h.vectorRate r z v (V r) y - h.sensorInserted hl z v (V r) y)
    (h.sensorInserted hl z v (V r) y)).trans (add_le_add
      ((hp.comp h hl z v (V r) y).trans hP) hL)
  rwa [sub_add_cancel,← add_assoc] at hE

end Room

end Gauge
end Critical.Shield.Method.Vary
