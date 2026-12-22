import Critical.SpatialRestartSwitchSurface



noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance switchHeaderPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 1024
open ProbabilityTheory
open scoped NNReal
local notation "χ" => compactTorusCharacter 1

local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
variable {s : ℝ} {Q : Measure UnitTorus}
local instance switchHeaderPairProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Shield.Alarm.OffBall Shield.Method
variable {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type} {x y : ι → UnitTorus} {R δ : ℝ} {ε : ℝ → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Cluster
variable [Fintype ι] [DecidableEq ι] {U V : Tap → Slot (ℕ → Ω)} {σ N : ℝ}

omit [Fintype ι] in
theorem separate_sub {F G : (ι → Tap) → ℂ} (h : Ordered.Separate F)
    (h' : Ordered.Separate G) : Ordered.Separate (fun v => F v - G v) := by
  intro i v
  obtain ⟨x,hx⟩ := h i v
  obtain ⟨y,hy⟩ := h' i v
  refine ⟨x-y,fun L => ?_⟩
  rw [map_sub]
  exact congrArg₂ (· - ·) (hx L) (hy L)

theorem separate_linear (h : Line (E:=Fiber) ν₀ U) :
    Ordered.Separate (fun v : ι → Tap => Ordered.linear ν₀ (fun j => U (v j))) := by
  intro l v
  exact Ordered.represented_add (f:=fun i u =>
    Ordered.markedAt ν₀ (fun j => U (Function.update v l u j)) i)
    Finset.univ (fun i => Ordered.marked_separate h i l v)

theorem profile_turn (ι : Type) [Fintype ι] [DecidableEq ι] (k : ℕ)
    (hs : 0 < s) (hr : 1 ≤ r) (ht : 8 ≤ t)
    {x y : ℂ} {a D : ℝ} (ha : 0 ≤ a)
    (hNear : ‖x - y‖ ≤ nearFee ι * a * Real.exp (-t/2))
    (hFar : t/4*(r*Real.sqrt s) ≤ d →
      ‖x‖ ≤ D * Cluster.cost ι * (Real.exp (-t/16)*cellProfile s r d k) ∧
      ‖y‖ ≤ D * Cluster.cost ι * (Real.exp (-t/16)*cellProfile s r d k))
    (h : D ≤ a) :
    ‖x-y‖ ≤ switchCost ι * a * Real.exp (-t/16) * cellProfile s r d k := by
  have hw : 0 ≤ cellProfile s r d k := by unfold cellProfile; positivity
  rw [mul_assoc (switchCost ι * a)]
  rcases le_total d (t/4*(r*Real.sqrt s)) with hd|hd
  · have hf : nearFee ι ≤ switchCost ι :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) (Cluster.cost_nonneg ι))
    exact hNear.trans (mul_le_mul (mul_le_mul_of_nonneg_right hf ha)
      (near_profile hs hr (by linarith only [ht]) hd k) (Real.exp_pos _).le
        (mul_nonneg (switchCost_nonneg _) ha))
  obtain ⟨hx,hy⟩ := hFar hd
  exact (norm_sub_le _ _).trans ((add_le_add hx hy).trans
    (switch_profile_cost a _ D D (by positivity) ha h h))

namespace MatchedPair
variable (h : MatchedPair (Seed.product P : Measure (ℕ → Ω)) U V s t σ) (hu : Surface W U s r (g/s^3) (H/s^3))
    (hv : Surface W V s r (g/s^3) (H/s^3)) (hc : CellBudget s r C) (ht : 8 ≤ t)
    (ha : s ≤ Real.exp (-t)) (hg : g ≤ 1) (hn : Fintype.card ι ≤ 5)
    (i : ι) (p q : ι → I)
include h hu hv hc ht ha hg hn i

theorem raw_bound :
    ‖Ordered.raw ν₀ (Ordered.nodes (bands U) p q) -
      Ordered.raw ν₀ (Ordered.nodes (bands V) p q)‖ ≤
    switchCost ι * (1/s^3)^Fintype.card ι * Real.exp (-t/16) * (C*s^2)^(2*Fintype.card ι-1) := by
  have hs := hc.positive
  have hf := switchCost_nonneg ι
  have hg' := (hu.plain 0).1
  refine (separate_sub (Ordered.plain_separate hu.meas)
      (Ordered.plain_separate hv.meas)).transfer hc (by positivity) i ?_ p q
  intro z
  refine profile_turn ι _ hs hc.large ht (D:=(g/s^3)^Fintype.card ι) (by positivity) ?_ ?_ ?_
  · obtain ⟨X,Y,hxy,hx,hy,_⟩ := h.matchSlots
    have hu' : Ordered.raw ν₀ (fun j => U (sample (z j))) =
        Ordered.raw ν₀ (fun j => X (z j)) :=
      congrArg (uvOrderedCumulant ν₀) (funext fun j => hx (z j))
    have hv' : Ordered.raw ν₀ (fun j => V (sample (z j))) =
        Ordered.raw ν₀ (fun j => Y (z j)) :=
      congrArg (uvOrderedCumulant ν₀) (funext fun j => hy (z j))
    rw [hu',hv']
    exact SwitchSlot.raw (fun j => hxy (z j)) hn hs (by linarith only [ht])
  · intro hd
    exact ⟨hu.distant_raw hc hn ht ha z i hd,hv.distant_raw hc hn ht ha z i hd⟩
  exact pow_le_pow_left₀ hg' (div_le_div_of_nonneg_right hg (by positivity)) _

theorem linear_bound (hN : 1 ≤ N) (hσ : 0 ≤ σ) (hH : H ≤ N*σ) :
    ‖Ordered.linear ν₀ (Ordered.nodes (bands U) p q) -
      Ordered.linear ν₀ (Ordered.nodes (bands V) p q)‖ ≤
    switchCost ι * (Fintype.card ι * (N*σ) * (1/s^3)^Fintype.card ι) * Real.exp (-t/16) *
      (C*s^2)^(2*Fintype.card ι-1) := by
  have hs := hc.positive
  have hf := switchCost_nonneg ι
  have hg' := (hu.plain 0).1
  have hN' := zero_le_one.trans hN
  refine (separate_sub (separate_linear hu.meas)
      (separate_linear hv.meas)).transfer hc (by positivity) i ?_ p q
  intro z
  refine profile_turn ι _ hs hc.large ht (D:=(Fintype.card ι:ℝ)*(H/s^3*(g/s^3)^(Fintype.card ι-1))) (by positivity) ?_ ?_ ?_
  · obtain ⟨X,Y,hxy,_,_,he⟩ := h.matchSlots
    rw [(he z).1,(he z).2]
    refine (SwitchSlot.linear (fun j => hxy (z j)) hn hs hσ).trans ?_
    have h₀ := nearFee_nonneg ι
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hσ hN) (by positivity))
      (show 0 ≤ (Fintype.card ι:ℝ) by positivity)) ?_
    exact le_of_eq (by ring)
  · intro hd
    exact ⟨hu.distant_linear hc hn ht ha z i hd,hv.distant_linear hc hn ht ha z i hd⟩
  rw [mul_assoc (Fintype.card ι:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h₀ := Fintype.card_pos_iff.mpr (Nonempty.intro i)
  rw [show N*σ*(1/s^3)^Fintype.card ι = N*σ/s^3*(1/s^3)^(Fintype.card ι-1) by
    rw [show N*σ/s^3 = N*σ*(1/s^3) by ring, mul_assoc (N*σ),←pow_succ',Nat.sub_add_cancel h₀]]
  exact mul_le_mul (div_le_div_of_nonneg_right hH (by positivity))
    (pow_le_pow_left₀ hg' (div_le_div_of_nonneg_right hg (by positivity)) _) (by positivity)
    (by positivity)
end MatchedPair

end Warm
end Critical.Tangent.Cubic

