import Critical.SpatialLast
import Critical.TransitSparseStages

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance TransitSparseDelayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance TransitSparseDelayProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


open Classical
variable {a' : Course (Space Ω) m} {k : ℕ} {γ : ℝ}

theorem delay_quarter (T : ℝ) (i : ℕ) :
    quarterTime T (i+1) = quarterTime (T-Real.log 2) i := by
  rw [quarterTime,quarterTime,mul_sub,Real.exp_sub,two_mul (Real.log _),
    Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2),pow_succ (4:ℝ) (i+1)]
  ring

theorem delay_step (T : ℝ) (i : ℕ) :
    stepRadius T (i+1) = stepRadius (T-Real.log 2) i := by
  rw [stepRadius,delay_quarter,stepRadius]

/-- At each fine dyadic time, only the retained common prefix contributes.
The two meshes may have different terminal lengths and different last steps. -/
structure Delayed (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (a a' : Course (Space Ω) m) (k j : ℕ) (T : ℝ) : Prop where
  bound : k ≤ a.r.k
  part : j ≤ k
  start : a.τ = a'.τ
  symbol : a.a = a'.a
  times : ∀ i ≤ j, a.r.t i = a'.r.t i
  phase : ∀ i ≤ j, a.pre i = a'.pre i
  masks : ∀ l < j, (sheet W a (ticks a) l).m = (sheet W a' (ticks a') l).m
  right : j < k → Real.exp (2*(T-Real.log 2)) ≤ a.r.t (j+1)

namespace Delayed
variable (h : Delayed W₀ a a' k j T)

include h in
theorem late {s : ℝ} (hs : s < Real.exp (2*(T-Real.log 2)))
    (hl : l ≤ k) (ht : a.r.t l ≤ s) : l ≤ j := by
  by_contra! h'
  exact not_lt_of_ge ((h.right (h'.trans_le hl)).trans
    ((a.r.increasing h' (hl.trans h.bound)).trans ht)) hs

include h in
theorem keep {s : ℝ} (hs : s < Real.exp (2*(T-Real.log 2))) (ht : a.τ ≤ s) :
    lastAt a.r k s = lastAt a'.r j s := by
  have ha := at_last (r := a.r) k ht
  have hb := at_last (r := a'.r) j (h.start.ge.trans ht)
  have hl := h.late hs (last_le a.r k s) ha
  have hr := last_le a'.r j s
  exact le_antisymm (Nat.le_findGreatest hl ((h.times _ hl).ge.trans ha))
    (Nat.le_findGreatest (hr.trans h.part) ((h.times _ hr).le.trans hb))

include h in
theorem delay (hK : 1 ≤ K) (hi : ⌈3*K⌉₊ ≤ i)
    (he : exception a W₀ k T b γ d K z x (i+1)) :
    exception a' W₀ j (T-Real.log 2) b γ d K z x i := by
  have hh := delayed_last (T := T-Real.log 2) hi
  have hs := (le_mul_of_one_le_left (sq_nonneg _) hK).trans_lt hh
  simp only [exception,delay_step,delay_quarter] at he ⊢
  obtain ⟨hb,he⟩ := he
  refine ⟨h.start.ge.trans hb,?_⟩
  rcases he with ⟨y,u,h₁,h₂,h₃⟩ | ⟨v,hv,h₁,h₂,u,h₃,h₄⟩
  · have ht := hb.trans (show quarterTime (T-Real.log 2) i ≤
        stepRadius (T-Real.log 2) i ^ 2 by
      rw [step_sq]; linarith only [quarter_pos (T-Real.log 2) i])
    have ha := congrArg a.pre (h.keep hs ht)
    exact .inl ⟨y,u,⟨h₁.phase.trans (ha.trans (h.phase _ (last_le _ _ _))),
      h₁.symbol.trans h.symbol,h₁.time,h₁.ready⟩,h₂,h₃⟩
  · have hl := h.late hh hv h₂
    refine .inr ⟨v,hl,h₁.trans_eq (h.times _ hl),(h.times _ hl).ge.trans h₂,u,h₃,?_⟩
    change (sheet W₀ a' (ticks a') v).m z u ≠ 0
    rw [← h.masks _ hl]
    exact h₄

include h in
theorem rare (hl : a.i.length ≤ a'.i.length) (hK : 1 ≤ K)
    (hr : Rare a' W₀ j (T-Real.log 2) b γ d K H) :
    Rare a W₀ k T b γ d K (H+((⌈3*K⌉₊:ℝ)+1)) := by
  obtain ⟨E,hE,hp,he⟩ := hr
  refine ⟨E,hE,hp.trans (Real.exp_le_exp.mpr (by linarith only [hl])),?_⟩
  intro z hz n x
  let f := (Finset.range n).filter (exception a W₀ k T b γ d K z x)
  let g := (Finset.range n).filter (exception a' W₀ j (T-Real.log 2) b γ d K z x)
  have hm : f ⊆ g.image Nat.succ ∪ Finset.range (⌈3*K⌉₊+1) := by
    intro i hi
    obtain ⟨hi,h₁⟩ := Finset.mem_filter.mp hi
    rw [Finset.mem_range] at hi
    rcases i with _|i
    · exact Finset.mem_union.mpr (.inr (Finset.mem_range.mpr (Nat.succ_pos _)))
    by_cases h₂ : ⌈3*K⌉₊ ≤ i
    · exact Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h.delay hK h₂ h₁⟩,rfl⟩))
    exact Finset.mem_union.mpr (.inr (Finset.mem_range.mpr (by omega)))
  have hb := (Finset.card_le_card hm).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hb
  refine le_trans (Nat.cast_le.mpr (hb.trans (Nat.add_le_add_right Finset.card_image_le _))) ?_
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
  exact add_le_add (he z hz n x) le_rfl

end Delayed

end Critical.Shield.Spatial
