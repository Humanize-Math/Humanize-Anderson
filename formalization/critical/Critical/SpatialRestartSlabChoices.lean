import Critical.SpatialRestartSlabGrid
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroSlabChoicesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance macroSlabChoicesSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroSlabChoicesBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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
open RealAxis.HeatSymbol (time)
variable {b}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem Spaced.prior {D : ℝ} {n o : ℕ} (hP : b.Spaced t D n l) (hl : l < s.grid.k)
    (ht : t ∈ s.grid.arc l) (ho : l ≤ o) :
    ∃ pick : Fin (2*n+1) → ℕ, ∃ hi : ∀ a, pick a < l,
      (∀ a, b.containsReading t D (pick a)) ∧
      (∀ a, 4*s.grid.t (pick a+1) ≤ radiusTime t ∧
        s.grid.t (l+1) ≤ A^(panelPower n)*s.grid.t (pick a+1)) ∧
      ∀ p : Ends, ∀ z, Cloud.CompactPast s.grid (fun r => h.mask r z) o n (panelPower n) A →
        ∃ a, priorShot (h:=h) (s.full_trial (Nat.succ_le_of_lt (hi a) |>.trans_lt hl)) l t p z := by
  obtain ⟨pick,hp,h₂⟩ := hP
  have ha' : 16 ≤ A := by linarith only [s.large]
  have h₀ (a) : pick a < l := (hp a).2.1
  have h₁ (a) : s.grid.t (l+1) ≤ A^(panelPower n)*s.grid.t (pick a+1) :=
    (hp a).2.2.2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith only [ha'] : 1 ≤ A)
        (show thermalSpan n ≤ panelPower n by unfold thermalSpan panelPower; omega))
      (s.grid.pos _).le)
  have he : Real.exp t ≤ Real.sqrt (s.grid.t (l+1)) := by
    have hh : time (-t) ≤ time (-(s.grid.logPoint (l+1))) := by
      rw [time,time,neg_neg,neg_neg]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ht.2) 2
    rw [s.grid.logPoint_time,min_eq_left hl,time,neg_neg] at hh
    exact (Real.le_sqrt (Real.exp_pos _).le (s.grid.pos _).le).mpr hh
  refine ⟨pick,h₀,fun a => (hp a).1,fun a => ⟨?_,h₁ a⟩,?_⟩
  · have hh := (s.grid.onArc hl.le ht).before
    change s.grid.t l ≤ time (-t) at hh
    rw [time,neg_neg] at hh
    have hu : s.grid.t (l+1) ≤ 4*radiusTime t :=
      (s.grid.step l hl).2.trans (mul_le_mul
        (by linarith only [q.setup.step,q.setup.small]) hh (s.grid.pos _).le (by norm_num))
    have hb := (hp a).2.2.1
    linarith only [hu,hb,mul_le_mul_of_nonneg_right ha' (s.grid.pos (pick a+1)).le]
  intro p z hz
  obtain ⟨a,hs⟩ := h.choose_earlier hl ho he p pick
    (fun a => s.grid.t (pick a+1)) (fun _ => s.grid.pos _) h₂ h₁
    (fun _ _ h₃ h₄ => s.grid.increasing (Nat.succ_le_succ h₃) ((Nat.succ_le_of_lt h₄).trans hl.le)) hz
  refine ⟨a,?_⟩
  rw [priorShot,panel_time ((Nat.succ_le_of_lt (h₀ a)).trans_lt hl),first_full s ((Nat.succ_le_of_lt (h₀ a)).trans_lt hl)]
  exact hs


omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem aligned_avoid {J : ℕ} {t : Finset ℕ} (ht : t.card ≤ J)
    (pick : Fin (J+1) → ℕ) (hj : j < s.grid.k) (hA : 0 < A)
    (hp : ∀ m n, m < n → A^2*s.grid.t (pick n+1) ≤ 8*s.grid.t (pick m+1)) :
    ∃ m, ∀ l ∈ t, l < j → pick m ≤ l → s.grid.t (pick m+1)/8 ≤
      s.grid.t (l+1)/(⌊A⌋₊:ℝ)^2 := by
  by_contra! h
  choose i hi hl hu hs using h
  have hh (m) : s.grid.t (i m+1) < A^2*(s.grid.t (pick m+1)/8) := by
    refine ((div_lt_iff₀' (sq_pos_of_pos s.rolling_good.2.1.1)).mp (hs m)).trans_le ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.floor_le hA.le) _) (div_nonneg (s.grid.pos _).le (by norm_num))
  have hd {m n} (hmn : m < n) : i m ≠ i n := by
    intro he
    have hu' := s.grid.increasing (Nat.succ_le_succ (hu m)) ((hl m).trans hj)
    rw [he] at hu'
    linarith only [hu',hh n,hp m n hmn]
  let g (m) : t := ⟨i m,hi m⟩
  have hg : Function.Injective g := by
    intro m n he
    have hv : i m = i n := congrArg Subtype.val he
    exact le_antisymm (le_of_not_gt (fun hm => hd hm hv.symm))
      (le_of_not_gt fun hm => hd hm hv)
  have he := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fin,Fintype.card_coe] at he
  omega


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem Spaced.options {k n o : ℕ} {η C ε b' D κ D' : ℝ} (hP : b.Spaced t D n j)
    (hj : j < s.grid.k) (hk : j ≤ k)
    (he : 0 ≤ ε) (hb : 0 ≤ b') (hp : FrozenWindow s (thermalSpan n) n b' K η C ε D' κ o) :
    ∃ pick : Fin (2*n+1) → ℕ, ∃ hi : ∀ a, pick a < j,
      (∀ a, b.containsReading t D (pick a)) ∧
      (∀ a, A*s.grid.t (pick a+1) ≤ s.grid.t (j+1) ∧ s.grid.t (j+1) ≤ A^(thermalSpan n)*s.grid.t (pick a+1)) ∧
      ∀ z : ℕ → Ω, Cloud.CompactPast s.grid (fun r => h.frozenMask r z) k n (thermalSpan n) A →
        ∀ x : UnitTorus, ∃ a : Fin (2*n+1), ∀ (v : Input) (U : Op) (V : ℕ → Op)
          {c Z : ℝ}, 0 ≤ c → h.FrozenFollows z v V (pick a) j →
          (∀ r ∈ Finset.Icc (pick a) j, ‖V r‖ ≤ Z) →
          c * ‖h.frozenVectorRate j z v U x‖ ≤
            A^(thermalLift n)*Real.exp (-η*A)*(c*‖kinetic v.2.1‖) +
            A^(thermalLift n)*(c*h.frozenEarly j ((hi a).trans hj) z x v V η Z) +
            c*‖h.frozenVectorRate j z 0 (U-V j) x‖ := by
  obtain ⟨pick,hp₀,hs⟩ := hP
  refine ⟨pick,fun i => (hp₀ i).2.1,fun i => (hp₀ i).1,fun i => (hp₀ i).2.2,?_⟩
  intro z hc x
  obtain ⟨u,hu,hu'⟩ := hc j hk hj x
  obtain ⟨a,ha'⟩ := aligned_avoid (show u.card ≤ 2*n by omega) pick hj s.pos
    (fun m r hm => (hs m r hm).trans (le_mul_of_one_le_left (s.grid.pos _).le (by norm_num)))
  have ha : h.FrozenVacant z x (A^2*Real.sqrt (s.grid.t (j+1)))
      (s.grid.t (pick a+1)/8) (pick a) j := by
    intro l hl he v hv
    obtain ⟨hi,hl'⟩ := Finset.mem_Ico.mp hl
    have hg : s.grid.t (j+1) ≤ A^(thermalSpan n)*s.grid.t (l+1) :=
      (hp₀ a).2.2.2.trans (mul_le_mul_of_nonneg_left
        (s.grid.increasing (Nat.succ_le_succ hi) (hl'.trans hj)) (pow_nonneg s.pos.le _))
    have hv' : dist v x ≤ (A^2+1)*Real.sqrt (s.grid.t (j+1)) := by
      rw [add_mul,one_mul]
      exact hv.trans (add_le_add le_rfl ((div_le_self (Real.sqrt_nonneg _) (by norm_num :
        (1:ℝ) ≤ 10)).trans (Real.sqrt_le_sqrt
          (s.grid.increasing (Nat.succ_le_succ hl'.le) hj))))
    by_contra hne
    exact (not_lt.mpr (ha' l (hu' l hl' hg v hv' hne) hl' hi)) he
  refine ⟨a,?_⟩
  intro v U V c Z hs hV hZ
  have hu := h.frozen_cascade hj (hp₀ a).2.1 z v V he hb hp hk (hp₀ a).2.2.1
    (hp₀ a).2.2.2 hc x ha hV hZ
  refine (mul_le_mul_of_nonneg_left (h.frozen_recent hj z v U (V j) x) hs).trans ?_
  rw [mul_add]
  refine add_le_add ((mul_le_mul_of_nonneg_left hu hs).trans_eq ?_) le_rfl
  dsimp only [frozenEarly,Board.area,thermalLift]
  rw [←pow_mul]
  ring


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
