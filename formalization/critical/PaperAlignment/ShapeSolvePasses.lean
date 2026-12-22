import PaperAlignment.ShapeSolvePartial

/-! Both differential tests are consequences of the same accepted arc and jump data. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solvePassesOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 725000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4



variable {σ g H M R : ℝ} {X : Bloc}

open Tangent.Match.ShapeSolve Tangent.Radii
variable {τ c : ℝ} {board₀ : Sensor ν₀ N A τ}
local notation "rad" => Tangent.Radii.radius N A τ
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => F.grid.firstFace (rtime i))
local notation "history" => shapeRecords h (rad 0) X

variable {D : ℝ} {J : ℕ → ℝ}
local notation "distance₀" => Cubic.fare J (indices j) (indices (j+1)) (rtime j) (rtime (j+1))
local notation "pay" => Cubic.pairCost (2048*(D*g*H))

variable {h}

include hw in
theorem Quoted.passes {board₀ : Sensor ν₀ N A τ} (e : Quoted (N:=N) (τ:=τ) h X j g H D J)
    (hm : MovingProbes m) (hj : j < endIndex) (hc : Faces h board₀)
    (hg : 0 ≤ g) (hh : 0 ≤ H) (hn : Cubic.LargeScale N) (ha : Cubic.Afford N)
    (hr : Regime c N τ) (ht : τ ≤ 1/400000) :
    board₀.Mean X j g H ∧ board₀.Third X j g H := by
  obtain ⟨hD,hD',hb,hf,hj'⟩ := e
  have e : Quoted (N:=N) (τ:=τ) h X j g H D J := ⟨hD,hD',hb,hf,hj'⟩
  have ho := shape_order hr board₀.fit hj
  have h₁ := (F.pinned r₀).scheduled board₀.fit hc.small hj.le
  have h₂ := (F.pinned r₀).scheduled board₀.fit hc.small hj
  have hi : indices j ≤ indices (j+1) := F.grid.first_le (ho.trans h₂.arc.2)
  have hp : 0 ≤ distance₀ := add_nonneg (sub_nonneg.mpr ho)
    (Finset.sum_nonneg fun l hl => (hj' l (Finset.mem_Ico.mp hl)).2.positive)
  have hy : Cubic.allowanceScale N ≤ Cubic.tinyCost N := by
    rw [← Cubic.LargeScale.power (zero_lt_one.trans_le hr.ready.large)]
    exact le_self_pow₀ hn.one (by decide)
  have hD₁ := hD'.trans hy
  have he := hn.prices hD hp hD' hb
  obtain ⟨hprice,hsize⟩ := ha D _ hD hp hD₁ (hb.trans hy)
  constructor
  · have hb' : distance₀ * pay ≤ N^(1/5000:ℝ)*g*H := by
      refine le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsize hg) hh)
      unfold Cubic.pairCost Cubic.fare
      ring
    have hu := e.partial hw hm hj hc hg hh (i:=indices (j+1)) ⟨hi,le_rfl⟩ h₂.arc ⟨ho,le_rfl⟩
    rw [hc.mean (j+1) hj X,board₀.slot_time _ hj] at hu
    have hv := hu.weaken hb' (sq_nonneg _)
    exact ⟨hv.scalar,hv.matrix,hv.fourth⟩
  have hm' : ∀ l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b ∈ F.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) →
      Room.RowBounds (history l b) (Cubic.tinyCost N) g H (board₀.meanBill j X) b P := by
    intro l hl b hx hu
    obtain ⟨_,h₂',h₃⟩ := hf l hl b hx hu
    refine ⟨(h₂'.mono hD₁).quote,h₃.trans
      (mul_le_mul_of_nonneg_right hD₁ (sq_nonneg _)),?_⟩
    refine shape_scalar_bound (board₀:=board₀) h hw X hj hn hr ht (hl.2.trans h₂.bound) hu.2 hg hh ?_
    have hbound := e.partial hw hm hj hc hg hh hl hx hu
    refine hbound.scalar.trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right he (mul_nonneg hg hh)))
    unfold Cubic.pairCost Cubic.fare
    ring
  have hjump : ∀ l ∈ Set.Ico (indices j) (indices (j+1)), let x := F.grid.logPoint (l+1)
      Cubic.Change ν₀ g H x (history l x) (history (l+1) x) (J l) := by
    intro l hl
    have hk : l+1 ≤ F.grid.k := hl.2.trans_le h₂.bound
    exact (hj' l hl).2.change
      ((h.active (Nat.le_of_succ_le hk) (F.grid.arc_right l)).admissible
        (h.safe_meas (Nat.le_of_succ_le hk)) (finite_inputJet h hw (Nat.le_of_succ_le hk) _ X))
      ((h.active hk (F.grid.arc_left (l+1))).admissible
        (h.safe_meas hk) (finite_inputJet h hw hk _ X))
  have hz := shape_segment h hw hm h₁.arc h₂.arc ho hi h₂.bound hm' hjump
  change Cubic.Route ν₀ (Cubic.tinyCost N) g H (board₀.meanBill j X)
    (rtime j) (history (indices j) (rtime j)) (rtime (j+1))
    (history (indices (j+1)) (rtime (j+1))) distance₀ at hz
  rw [hc.slots j hj.le X,hc.slots (j+1) hj X] at hz
  have hbill := (ha (Cubic.tinyCost N) _ (hD.trans hD₁) hp le_rfl (hb.trans hy)).1
  exact ⟨_,_,hD.trans hD₁,hp,hbill,hz⟩

end ShapeGauges
end Critical.Shield.Method.Vary
