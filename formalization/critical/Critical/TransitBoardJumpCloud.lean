import Critical.SpatialRestartSlabEighth
import Critical.TransitFlatLast

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardJumpCloudFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance boardJumpCloudSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance boardJumpCloudBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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
variable {D ε : ℝ} {n o l₀ : ℕ} {g δ : ℝ}
variable {b} [IsFiniteMeasure μ]



def EndDensity (h : s.Room w) (n f : ℕ) (z : Z₀) : Prop :=
  ∀ x : UnitTorus, ∃ t : Finset ℕ, t.card ≤ n ∧
    ∀ l < s.grid.k, s.grid.t s.grid.k ≤ A^f*s.grid.t (l+1) →
    ∀ y, dist y x ≤ (A^2+1)*Real.sqrt (s.grid.t s.grid.k) → h.mask l z y ≠ 0 → l ∈ t

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem end_time {j : ℕ} (hj : s.terminalCut ≤ j) (hk : j < s.grid.k) :
    s.grid.t (j+1) = radiusTime (-β*A) := by
  have he := s.grid.logPoint_time (j+1)
  rw [min_eq_left (show j+1 ≤ s.grid.k from hk),s.cut_range.2.2 _ hj hk,
    RealAxis.HeatSymbol.time,neg_neg] at he
  exact he.symm

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem final_time (s : Gauge W φ m B A) :
    s.grid.t s.grid.k = radiusTime (-β*A) := by
  have he := s.grid.logPoint_time s.grid.k
  rw [min_self,show s.grid.logPoint s.grid.k = -β*A from final_radius (s.sample 0),
    RealAxis.HeatSymbol.time,neg_neg] at he
  exact he.symm

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem end_density {z : Z₀} {f n : ℕ} (hk : s.terminalCut < s.grid.k)
    (hz : Cloud.CompactPast s.grid (fun r => h.mask r z) s.terminalCut n f A) :
    Cloud.CompactPast s.grid (fun r => h.mask r z) s.grid.k (n+2) f A ∧ EndDensity h (n+2) f z := by
  have he := (end_time le_rfl hk).trans (final_time s).symm
  have hd : EndDensity h (n+2) f z := by
    intro x
    obtain ⟨U,hu,hU⟩ := hz s.terminalCut le_rfl hk x
    rw [he] at hU
    refine ⟨Insert.insert (s.terminalCut+1) (Insert.insert s.terminalCut U),?_,?_⟩
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hu)))
    intro l hl h₁ y hy hm
    simp only [Finset.mem_insert]
    by_cases hr : l < s.terminalCut
    · exact Or.inr (Or.inr (hU l hr h₁ y hy hm))
    have := s.cut_range.2.1
    omega
  refine ⟨?_,hd⟩
  intro j hj hj' x
  rcases le_total j s.terminalCut with h₁|h₁
  · obtain ⟨U,hU,hU'⟩ := hz j h₁ hj' x
    exact ⟨U,hU.trans (by omega),hU'⟩
  obtain ⟨U,hU,hU'⟩ := hd x
  rw [end_time h₁ hj',← final_time s]
  exact ⟨U,hU,fun l hl => hU' l (hl.trans hj')⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem end_choose (h : s.Room w) {l n f : ℕ} (hl : l ≤ s.grid.k)
    {r : ℝ} (hr : r ≤ Real.sqrt (s.grid.t s.grid.k)) (p : UnitTorus × UnitTorus)
    (I : Fin (2*n+1) → ℕ) (T : Fin (2*n+1) → ℝ)
    (ht : ∀ i, 0 < T i)
    (hs : ∀ i j, i < j → A^2*T j ≤ T i)
    (hc : ∀ i, s.grid.t s.grid.k ≤ A^f*T i)
    (hd : ∀ i g, I i ≤ g → g < l → T i ≤ s.grid.t (g+1))
    {z : ℕ → Ω} (hz : EndDensity h n f z) :
    ∃ i, ∀ x : UnitTorus, x = p.1 ∨ x = p.2 →
      h.Vacant z x (A^2*r) (2*(T i/16)) (I i) l := by
  classical
  obtain ⟨t,htt,h₁'⟩ := hz p.1
  obtain ⟨u,hu,h₂'⟩ := hz p.2
  have hu' : (t ∪ u).card ≤ 2*n := (Finset.card_union_le _ _).trans (by omega)
  by_contra! hfail
  unfold Vacant at hfail
  push_neg at hfail
  choose x hx g hg hg' y hy hy' using hfail
  have hh (i) : g i ∈ t ∪ u := by
    obtain ⟨hi,hj⟩ := Finset.mem_Ico.mp (hg i)
    have h₁ := (hc i).trans (mul_le_mul_of_nonneg_left (hd i (g i) hi hj)
      (pow_nonneg s.pos.le _))
    have h₂ : dist (y i) (x i) ≤ (A^2+1)*Real.sqrt (s.grid.t s.grid.k) := by
      rw [add_mul,one_mul]
      exact (hy i).trans (add_le_add (mul_le_mul_of_nonneg_left hr (sq_nonneg _))
        ((div_le_self (Real.sqrt_nonneg _) (by norm_num : (1:ℝ) ≤ 10)).trans
          (Real.sqrt_le_sqrt (s.grid.increasing ((Nat.succ_le_of_lt hj).trans hl) le_rfl))))
    rw [Finset.mem_union]
    rcases hx i with he|he
    · rw [he] at h₂
      exact Or.inl (h₁' _ (hj.trans_le hl) h₁ _ h₂ (hy' i))
    · rw [he] at h₂
      exact Or.inr (h₂' _ (hj.trans_le hl) h₁ _ h₂ (hy' i))
  have hh' (i) : s.grid.t (g i+1) < A^2*(2*(T i/16)) := by
    refine ((div_lt_iff₀' (sq_pos_of_pos s.rolling_good.2.1.1)).mp (hg' i)).trans_le ?_
    have := ht i
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.floor_le s.pos.le) _) (by positivity)
  have he {i j} (hij : i < j) : g i ≠ g j := by
    intro heq
    have hu := hd i (g i) (Finset.mem_Ico.mp (hg i)).1 (Finset.mem_Ico.mp (hg i)).2
    rw [heq] at hu
    linarith only [hu,hh' j,hs i j hij,ht i]
  let e (i) : ↥(t ∪ u) := ⟨g i,hh i⟩
  have he' : Function.Injective e := by
    intro i j hij
    have hh : g i = g j := congrArg Subtype.val hij
    exact le_antisymm (le_of_not_gt (fun hm => he hm hh.symm))
      (le_of_not_gt fun hm => he hm hh)
  have hx' := Fintype.card_le_of_injective e he'
  rw [Fintype.card_fin,Fintype.card_coe] at hx'
  omega


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
