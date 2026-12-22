import Critical.TangentDuoTurnPaid

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance turnFarFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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
local instance turnFarSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance turnFarBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

open Tangent.Match
variable {E : Set (ℕ → Ω)} {D χ u₀ : ℝ} {n o : ℕ}

local notation "Z₀" => ℕ → Ω
variable {f r : ℕ}

local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h
local notation "rad" => b.grid.scale
local notation "front" => (level) (k+1)
local notation "before" => (level) k
local notation "openTime" => s.grid.t ((front)+1)
local notation "span" => 80+2+2*(4*turnSites n)


open PlatePulse
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "end₁" => (level) (j+1)
local notation "S₁" => h.safe (end₁)
local notation "k₀" => b.panelIndex j i
local notation "rk" => s.flat_shot b.grid k
local notation "time₁" => b.grid.atTime k
local notation "tube" => A^2*(rad k)


local notation "pay" => Shot.factor A (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X
local notation "vr" => forward (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X
local notation "sold" => b.earlierMark k X (vr) (pay) (rk)



theorem turn_cost {γ : ℝ} (hg : 0 < γ) (c u : ℝ) :
    ∀ᶠ A in atTop,
      4096*(Real.exp A^21)^11*Real.sqrt (Real.exp (-(γ*A^2)))*Real.exp ((c+3)*A) ≤
        Real.exp (-u*A) := by
  filter_upwards [eventually_ge_atTop (4096:ℝ),eventually_ge_atTop (2*(c+u+300)/γ)] with A ha h
  have hp : 4096 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
  have hA : 0 ≤ A := by linarith only [ha]
  have ht : 2*(c+u+300)*A ≤ γ*A^2 := by
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hg).mp h) hA]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (Real.exp A^21)^11))
    (Real.sqrt_nonneg _)) (Real.exp_pos _).le).trans ?_
  rw [←pow_mul,←Real.exp_nat_mul,←Real.exp_add,
    Real.sqrt_eq_rpow,←Real.exp_mul,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  norm_num
  linarith only [ht,hA]


local notation "read₁" => b.earlierMark (j+1) X (vr) (pay) (rk)
local notation "spot" => A^2/32769*Real.exp (time₁)

theorem turn_opposite (hβ : β ≤ 1/100000000)
    (hA : 32769 ≤ A) (hc : 45 ≤ c)
    (hH : (pay) ≤ H) (hfar : tube < dist p.1 p.2)
    (hbig : b.PanelWide (j+1) X (vr) (pay) (Real.exp A*(pay)) c)
    (hv : ‖(vr)‖ ≤ Real.exp (8*A)*(pay))
    (h₁ : 4/β^2 ≤ Real.exp A)
    (hcount : (s.grid.k:ℝ)+1 ≤ Real.exp (2*A)) (hacc : s.Account (Real.exp (2*A)))
    (h₅ : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (h₆ : 1/(h.contact (rk).bound (rk).arc).S ≤ Real.exp (3*A))
    (hs : (ν₀).real (S₁)ᶜ ≤ Real.exp (-256*((c+65)*A))) (hk : k ≤ j+1)
    {P₁ E₁ : ℝ} (hh : SlotSize (h.contact (rk).bound (rk).arc) (spot) P₁ E₁)
    (h₂ : 4096*P₁^11*Real.sqrt E₁*Real.exp ((c+9)*A) ≤ Real.exp (-30*A)) :
    PlatePaid W ρ A c (H/(pay)) (turnTotal A θ o n)
      (fun z => (pay)⁻¹*‖Reading.report (h.contact (rk).bound (rk).arc).positive ((read₁) z) p‖) := by
  let R := 4096*P₁^11*Real.sqrt E₁
  have ha := s.pos
  have hp := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hg := hp.le.trans hH
  have hg' : 0 ≤ H/(pay) := by positivity
  have h₀ : 16 ≤ A := by linarith
  obtain ⟨Z,hZ,hz⟩ := PanelWide.all_costs b hbig (by linarith only [hc]) hp hv h₀ h₁ hcount hacc (rk) h₆
  have hR : 0 ≤ R := by have := hh.large; unfold R; positivity
  have he : 1 ≤ Real.exp ((c+6)*A) := Real.one_le_exp_iff.mpr (by positivity)
  have he' : 3 ≤ Real.exp (3*A) := by linarith only [hA,Real.add_one_le_exp (3*A)]
  have hu : Bound ν₀ 128 (fun _ => (1:ℝ)) (Real.exp ((c+6)*A)) := Bound.constant (by simpa using he)
  have hz' := hZ.norm.limit (by decide : 128 ≤ 256)
  have hv₀ := ((hu.add hz' (by decide)).add hz' (by decide)).scale R
  rw [Real.norm_of_nonneg hR] at hv₀
  let Y (z : ℕ → Ω) : ℝ := R * (1+‖Z z‖+‖Z z‖)
  have hv₁ : Bound ν₀ 128 Y (Real.exp (-30*A)) := by
    refine hv₀.mono ((mul_le_mul_of_nonneg_left ?_ hR).trans h₂)
    rw [show (c+9)*A = 3*A+(c+6)*A by ring,Real.exp_add]
    linarith only [mul_le_mul_of_nonneg_right he' (Real.exp_pos ((c+6)*A)).le]
  have hc' : PlatePaid W ρ A c (H/(pay)) 1 (fun _ => 0) :=
    PlatePaid.flat (by norm_num) le_rfl (by positivity) (by positivity)
  have hY : PlatePaid W ρ A c (H/(pay)) 1 Y := by
    obtain ⟨F,Q,hF,_⟩ := hc'
    exact ⟨F,Y,hF,hv₁.mono (by rw [one_mul]),.of_forall fun _ =>
      le_add_of_nonneg_left (norm_nonneg _)⟩
  have hbase : 1+1 ≤ turnTotal A θ o n := by
    have hu : 1 ≤ A := by linarith
    have ht : 1 ≤ turnTravel A o n := by
      unfold turnTravel
      exact (one_le_pow₀ (n:=ticket o n) hu).trans (le_add_of_nonneg_right (by positivity))
    have hr : 1 ≤ turnCost A o n := by
      unfold turnCost
      exact le_add_of_nonneg_left (by unfold turnTravel; positivity)
    unfold turnTotal turnBack
    exact add_le_add (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity))
      (one_le_mul_of_one_le_of_one_le ht (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr)
        (one_le_pow₀ hu)))) le_rfl
  refine PlatePaid.mono (u:=1+1) ?_ hg' hbase
  refine hY.ignore hg' ha.le (h.safe_meas (s.flat_shot b.grid (j+1)).bound).compl
    (hs.trans (Real.exp_le_exp.mpr (by linarith only [ha]))) ?_ ?_
  · have hh₀ := PanelWide.row b hbig (rk) p hacc h₅ (by positivity)
    refine (hh₀.weighted (inv_nonneg.mpr hp.le) (g:=fun z => (pay)⁻¹*‖(Reading.report (h.contact (rk).bound (rk).arc).positive (b.earlierMark (j+1) X (vr) (pay) (rk) z) p)‖)
      (.of_forall fun z => (Real.norm_of_nonneg (by positivity)).le)).mono ?_
    rw [←mul_assoc,show (pay)⁻¹ * Real.exp ((c+13)*A) * (Real.exp A*(pay)) =
        Real.exp ((c+13)*A)*Real.exp A by field_simp; ring,←Real.exp_add,Real.exp_le_exp]
    linarith only [ha]
  have hi := b.panel_bound hβ k
  have hsize : Real.exp (time₁) ≤ spot := le_mul_of_one_le_left (Real.exp_pos _).le
    ((one_le_div (by norm_num : (0:ℝ)<32769)).mpr
      (hA.trans (le_self_pow₀ (by linarith only [hA]) (by decide))))
  have hdist : 32769*(spot) < dist p.1 p.2 := by
    rw [show 32769*(spot) = tube by change _ = A^2*Real.exp (time₁);ring]
    exact hfar
  have hwidth : Real.sqrt (s.grid.t ((before)+1)) ≤ 2*(spot) :=
    (terminal_after hi (rk).arc).2.trans (mul_le_mul_of_nonneg_left hsize (by norm_num))
  filter_upwards [b.terminal_reach (j+1) X (vr) (pay) hi,hz] with z hT hZ hs'
  have hold := Shot.later_safe h (b.terminal_levels hk) (not_not.mp hs')
  have h₇ := hh.report_west (vr).2.1 (b.earlierJet (j+1) X (vr) (pay) (before) z)
    (z := z) hp hdist
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hp.le) (norm_nonneg _)),
    inv_mul_le_iff₀ hp]
  refine (h₇ ?_).trans ?_
  · intro u f hu hf
    rw [←inner_conj_symm]
    have he : (spot) + Real.sqrt (s.grid.t ((before)+1)) + (spot) < dist p.2 p.1 := by
      rw [dist_comm];linarith only [hwidth,hdist,hh.pos]
    rw [show ⟪b.earlierJet (j+1) X (vr) (pay) (before) z (f:H₀),(u:H₀)⟫_ℂ = 0 from
      hT hold hf hu he,map_zero]
  · have hc₀ : 0 ≤ Y z := by unfold Y; positivity
    rw [Real.norm_of_nonneg hc₀]
    have hh := le_trans (le_abs_self (Z z)) (Real.norm_eq_abs _).ge
    have hu := mul_le_mul_of_nonneg_left hh hp.le
    have h₈ := add_le_add (add_le_add (le_refl (pay)) (hZ.2.1.trans hu))
      ((hZ.2.2 _ (rk).bound).trans hu)
    refine (mul_le_mul_of_nonneg_left h₈ hR).trans_eq ?_
    unfold Y R
    ring

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
