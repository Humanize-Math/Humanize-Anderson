import Critical.SpatialRestartSlabGrid
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroSlabSpacingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
 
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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance macroSlabSpacingSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroSlabSpacingBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

variable {μ : Measure (ℕ → Ω)} {κ Y : ℝ}
local notation "Z₀" => (ℕ → Ω)

local notation "η₁" => (1/100000000 : ℝ)

variable {ε D : ℝ} {n o : ℕ}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem grid_round (hg : 10 ≤ Real.log A) (hθ : θ ≤ 1/5000000000) (hy : b.grid.atTime 0 ≤ y) (ht : y ≤ -β*A) :
    ∃ r ≤ endIndex, y-Real.log A/4 ≤ b.grid.atTime r ∧ b.grid.atTime r ≤ y := by
  let r := Nat.findGreatest (fun j => b.grid.atTime j ≤ y) (endIndex)
  have hr : r ≤ endIndex := Nat.findGreatest_le _
  have hv : b.grid.atTime r ≤ y :=
    Nat.findGreatest_spec (P:=fun j => b.grid.atTime j ≤ y) (Nat.zero_le _) hy
  refine ⟨r, hr, ?_, hv⟩
  rcases hr.eq_or_lt with he|hl
  · rw [he,b.grid.last]
    linarith only [hg,ht]
  have he : y ≤ b.grid.atTime (r+1) := by
    refine le_of_not_gt fun h => ?_
    have : r+1 ≤ r := Nat.le_findGreatest (P:=fun j => b.grid.atTime j ≤ y) hl h.le
    omega
  have hgap : b.grid.atTime (r+1)-b.grid.atTime r ≤ θ*Real.log A+1 := by
    rw [FlatGrid.atTime, FlatGrid.atTime, min_eq_left (show r+1 ≤ endIndex from hl),
      min_eq_left hl.le]
    exact (b.grid.part.widths r hl).2
  linarith only [he,hgap,hg,mul_le_mul_of_nonneg_right hθ (by linarith only [hg] : 0 ≤ Real.log A)]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem fine_width (hi : i < s.grid.k) (ht : t ∈ s.grid.arc i) :
    s.grid.logPoint (i+1) ≤ t + 1 := by
  have hh := (s.grid.onArc hi.le ht).before
  change s.grid.t i ≤ RealAxis.HeatSymbol.time (-t) at hh
  rw [RealAxis.HeatSymbol.time,neg_neg] at hh
  have he := (s.grid.step i hi).2.trans (mul_le_mul
    (by linarith only [q.setup.step,q.setup.small] : _ ≤ (2:ℝ)) hh
    (s.grid.pos _).le (by norm_num))
  have hr := s.grid.logPoint_time (i+1)
  rw [min_eq_left (show i+1 ≤ s.grid.k from hi),RealAxis.HeatSymbol.time,neg_neg] at hr
  rw [←hr] at he
  have hx : Real.exp (s.grid.logPoint (i+1))^2 ≤ Real.exp (t+1)^2 := by
    rw [Real.exp_add,mul_pow,mul_comm]
    exact he.trans (mul_le_mul_of_nonneg_right (by nlinarith only [Real.add_one_le_exp 1]) (sq_nonneg _))
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp] at hx
  norm_num at hx
  linarith only [hx]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem fine_scale (hi : i < s.grid.k) (hj : j < s.grid.k) (k : ℕ)
    (ht : (k:ℝ)*Real.log A + 2*s.grid.logPoint (i+1) ≤ 2*s.grid.logPoint (j+1)) :
    A^k*s.grid.t (i+1) ≤ s.grid.t (j+1) := by
  have hv {r : ℕ} (hr : r < s.grid.k) :
      s.grid.t (r+1) = Real.exp (2*s.grid.logPoint (r+1)) := by
    have hh := s.grid.logPoint_time (r+1)
    rw [min_eq_left (show r+1 ≤ s.grid.k from hr),RealAxis.HeatSymbol.time,neg_neg] at hh
    rw [←hh,two_mul,Real.exp_add,sq]
  rw [hv hi,hv hj,show A^k = Real.exp (k*Real.log A) by rw [Real.exp_nat_mul,Real.exp_log s.pos],
    ← Real.exp_add,Real.exp_le_exp]
  exact ht

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem grid_spacing (hg : 10 ≤ Real.log A) (hθ : θ ≤ 1/5000000000)
    (hj : j < s.grid.k) (hD : (thermalRange n:ℝ) ≤ D)
    (hstart : b.grid.atTime 0 ≤ t - D*Real.log A)
    (hleft : t - (panelPower n:ℝ)*Real.log A ≤ s.grid.logPoint (j+1))
    (hright : s.grid.logPoint (j+1) ≤ t + 1) : b.Spaced t D n j := by
  let L := Real.log A
  let y := s.grid.logPoint (j+1)
  have he : y ≤ -β*A := (s.grid.logPoint_mono (show j+1 ≤ s.grid.k from hj)).trans_eq (final_radius (s.sample 0))
  have hg' : 10 ≤ L := hg
  have hp : 0 ≤ L := by linarith only [hg']
  have hD₁ : (panelPower n:ℝ) + (3+8*(n:ℝ)) ≤ D := by
    unfold thermalRange thermalSpan at hD
    push_cast at hD
    linarith only [hD]
  have hx (a : Fin (2*n+1)) :
      ∃ i : ℕ, b.containsReading t D i ∧ i < j ∧
        y-(5/4+2*(a.val:ℝ))*L ≤ s.grid.logPoint (i+1) ∧
        s.grid.logPoint (i+1) ≤ y-(3/4+2*(a.val:ℝ))*L := by
    let u := y-(1+2*(a.val:ℝ))*L
    have hu : u ≤ y- L := by
      unfold u
      linarith only [mul_nonneg (Nat.cast_nonneg a.val : (0:ℝ) ≤ a.val) hp]
    have hm : (a.val:ℝ) ≤ 2*(n:ℝ) := by
      exact_mod_cast (show a.val ≤ 2*n by omega)
    have h₀ : t-D*L ≤ u-L/4 := by
      have hh := mul_le_mul_of_nonneg_right (show (panelPower n:ℝ)+(1+2*(a.val:ℝ))+1/4 ≤ D by
        linarith only [hD₁,hm,(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) hp
      change t - (panelPower n:ℝ)*L ≤ y at hleft
      unfold u
      linarith only [hh,hleft]
    have hy : u ≤ y := hu.trans (sub_le_self _ hp)
    obtain ⟨r, hr, h₁, h₂⟩ := b.grid_round hg hθ
      (hstart.trans (h₀.trans (sub_le_self _ (div_nonneg hp (by norm_num))))) (hy.trans he)
    let i := s.grid.firstFace (b.grid.atTime r)
    have hi : i ≤ j := s.grid.first_le (h₂.trans hy)
    have hw := fine_width (hi.trans_lt hj) (s.flat_shot b.grid r).arc
    change s.grid.logPoint (i+1) ≤ b.grid.atTime r+1 at hw
    have hi' : i < j := hi.lt_of_ne (by
      intro heq
      rw [heq] at hw
      change y ≤ b.grid.atTime r+1 at hw
      linarith only [hw,h₂,hu,hg'])
    change y ≤ t+1 at hright
    refine ⟨i,⟨r,hr,⟨h₀.trans h₁,?_⟩,rfl⟩,hi',?_,?_⟩
    · linarith only [h₂,hu,hright,hg']
    · have h₃ : b.grid.atTime r ≤ s.grid.logPoint (i+1) := (s.flat_shot b.grid r).arc.2
      change u-L/4 ≤ b.grid.atTime r at h₁
      unfold u at h₁
      linarith only [h₁,h₃]
    · unfold u at h₂
      linarith only [h₂,hw,hg']
  choose pick ha hi hlow hhigh using hx
  refine ⟨pick,fun a => ⟨ha a,hi a,?_,?_⟩,?_⟩
  · have hh := fine_scale ((hi a).trans hj) hj 1
    rw [pow_one] at hh
    apply hh
    norm_num
    change L + 2*s.grid.logPoint (pick a+1) ≤ 2*y
    linarith only [hhigh a,hp,mul_nonneg (Nat.cast_nonneg a.val : (0:ℝ) ≤ a.val) hp]

  · have hm : (a.val:ℝ) ≤ 2*(n:ℝ) := by
      exact_mod_cast (show a.val ≤ 2*n by omega)
    have h₀ : (thermalSpan n:ℝ) = 3+8*(n:ℝ) := by
      unfold thermalSpan
      push_cast
      ring
    have hh : 2*y ≤ (thermalSpan n:ℝ)*L + 2*s.grid.logPoint (pick a+1) := by
      rw [h₀]
      linarith only [hlow a,hp,mul_le_mul_of_nonneg_right hm hp]
    have hv {r : ℕ} (hr : r < s.grid.k) :
        s.grid.t (r+1) = Real.exp (2*s.grid.logPoint (r+1)) := by
      have hr' := s.grid.logPoint_time (r+1)
      rw [min_eq_left (show r+1 ≤ s.grid.k from hr),RealAxis.HeatSymbol.time,neg_neg] at hr'
      rw [←hr',two_mul,Real.exp_add,sq]
    rw [hv hj,hv ((hi a).trans hj),show A^(thermalSpan n) = Real.exp ((thermalSpan n)*Real.log A)
      by rw [Real.exp_nat_mul,Real.exp_log s.pos], ← Real.exp_add,Real.exp_le_exp]
    exact hh
  intro a r ha
  refine fine_scale ((hi r).trans hj) ((hi a).trans hj) 2 ?_
  have h₀ : (a.val:ℝ)+1 ≤ r.val := by
    exact_mod_cast (show a.val+1 ≤ r.val from ha)
  norm_num
  change 2*L + 2*s.grid.logPoint (pick r+1) ≤ 2*s.grid.logPoint (pick a+1)
  linarith only [hhigh r,hlow a,mul_le_mul_of_nonneg_right h₀ hp,hp]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
