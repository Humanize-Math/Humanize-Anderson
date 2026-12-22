import Critical.TangentFlowSpaceShare


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSpaceOutsideFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance ovSpaceOutsideProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Shield.Alarm.OffBall Shield.Method
variable {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type} {x y : ι → UnitTorus} {R δ : ℝ} {ε : ℝ → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace LocalEntry

def Outside [Fintype ι] (p : ι → Ends) (d : ℝ) : Prop :=
  ∃ i j : ι, ∃ u v : Bool, Cluster.Slots.span ι * (d/400) ≤
    dist (if u then (p i).1 else (p i).2) (if v then (p j).1 else (p j).2)

theorem cumulant [Fintype ι] (X : ι → (ℕ → Ω) → ℂ) (p : ι → Ends) (c : ι → ℝ)
    (hs : 0 < s) (hr : 1 ≤ r) (hc : Fintype.card ι ≤ 4)
    (hq : Cluster.cost ι ≤ wireCost)
    (hw : ∀ i, LocalEntry W (X i) (p i) s r (c i)) (hx : Outside p d) :
    Distant s r d (∏ i, c i) (uvOrderedCumulant ν₀ X) := by
  intro hd
  have hp : ∀ i, 0 ≤ c i := fun i => (hw i).1
  choose Y hy hf using fun i => (hw i).2
  obtain ⟨i,j,u,v,hx⟩ := hx
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hd' : 0 < d := lt_of_lt_of_le (by positivity) hd
  have h := Wire.distant (x:=fun k => (p k).1) (y:=fun k => (p k).2)
    hf hc (by positivity : 0 < d/400)
    (div_le_div_of_nonneg_right hd (by norm_num)) (share_pos _ _ _).le i j u v hx
  rw [uvOrderedCumulant_congr_ae _ _ hy,uvOrderedCumulant_mul_slots,norm_mul,norm_prod]
  have hc' (j : ι) : ‖(c j:ℂ)‖ = c j := by rw [Complex.norm_real,Real.norm_of_nonneg (hp _)]
  simp_rw [hc']
  exact mul_le_mul_of_nonneg_left (h.trans (share_mul _ _ _ hq))
    (Finset.prod_nonneg fun i _ => hp i)

private theorem outside₂ (p q : Ends) :
    Outside ![p,q] (span₂ p q) := by
  by_contra h
  unfold Outside at h
  simp only [not_exists,not_le] at h
  have hc := And.intro (h 0 0 true false) <| And.intro (h 0 1 true true) (h 0 1 true false)
  norm_num [Cluster.Slots.span,span₂,legs] at hc
  linarith only [hc,dist_nonneg (x:=p.1) (y:=p.2),dist_nonneg (x:=p.1) (y:=q.1),
    dist_nonneg (x:=p.1) (y:=q.2)]

theorem two {X Y : (ℕ → Ω) → ℂ} {p q : Ends}
    (h0 : LocalEntry W X p s r A)
    (h1 : LocalEntry W Y q s r B)
    (hs : 0 < s) (hr : 1 ≤ r) :
    Distant s r (span₂ p q) (A*B) (pair ν₀ X Y) := by
  have hq : Cluster.cost (Fin 2) ≤ wireCost := by
    unfold wireCost
    linarith only [Cluster.cost_nonneg (Fin 2), Cluster.cost_nonneg (Fin 3),
      Cluster.cost_nonneg (Fin 4)]
  have hw : ∀ i, LocalEntry W (![X,Y] i) (![p,q] i) s r (![A,B] i) := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
  have ht := cumulant ![X,Y] ![p,q] ![A,B] hs hr (by simp) hq hw
    (outside₂ p q)
  rwa [Formal.ordered_pair,show (∏ i, ![A,B] i) = A*B by
    simp [Fin.prod_univ_succ,mul_assoc]] at ht


private theorem outside₃ (p q z : Ends) :
    Outside ![p,q,z] (span₃ p q z) := by
  by_contra h
  unfold Outside at h
  simp only [not_exists,not_le] at h
  have hc := And.intro (h 0 0 true false) <| And.intro (h 0 1 true true) <| And.intro (h 0 1 true false) <| And.intro (h 0 2 true true) (h 0 2 true false)
  norm_num [Cluster.Slots.span,span₂,span₃,legs] at hc
  rw [show ![p,q,z] 2 = z from rfl] at hc
  linarith only [hc,dist_nonneg (x:=p.1) (y:=p.2),dist_nonneg (x:=p.1) (y:=q.1),
    dist_nonneg (x:=p.1) (y:=q.2),
    dist_nonneg (x:=p.1) (y:=z.1),dist_nonneg (x:=p.1) (y:=z.2)]

theorem three {X Y Z : (ℕ → Ω) → ℂ} {p q z : Ends}
    (h0 : LocalEntry W X p s r A)
    (h1 : LocalEntry W Y q s r B)
    (h2 : LocalEntry W Z z s r C)
    (hs : 0 < s) (hr : 1 ≤ r) :
    Distant s r (span₃ p q z) (A*B*C) (triple ν₀ X Y Z) := by
  have hq : Cluster.cost (Fin 3) ≤ wireCost := by
    unfold wireCost
    linarith only [Cluster.cost_nonneg (Fin 2), Cluster.cost_nonneg (Fin 3),
      Cluster.cost_nonneg (Fin 4)]
  have hw : ∀ i, LocalEntry W (![X,Y,Z] i) (![p,q,z] i) s r (![A,B,C] i) := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have ht := cumulant ![X,Y,Z] ![p,q,z] ![A,B,C] hs hr (by simp) hq hw
    (outside₃ p q z)
  rwa [Formal.ordered_three,show (∏ i, ![A,B,C] i) = A*B*C by
    simp [Fin.prod_univ_succ,mul_assoc]] at ht


private theorem outside₄ (p q z w : Ends) :
    Outside ![p,q,z,w] (span₄ p q z w) := by
  by_contra h
  unfold Outside at h
  simp only [not_exists,not_le] at h
  have hc := And.intro (h 0 0 true false) <| And.intro (h 0 1 true true) <| And.intro (h 0 1 true false) <| And.intro (h 0 2 true true) <| And.intro (h 0 2 true false) <| And.intro (h 0 3 true true) (h 0 3 true false)
  norm_num [Cluster.Slots.span,span₂,span₃,span₄,legs] at hc
  rw [show ![p,q,z,w] 2 = z from rfl,show ![p,q,z,w] 3 = w from rfl] at hc
  linarith only [hc,dist_nonneg (x:=p.1) (y:=p.2),dist_nonneg (x:=p.1) (y:=q.1),
    dist_nonneg (x:=p.1) (y:=q.2),
    dist_nonneg (x:=p.1) (y:=z.1),dist_nonneg (x:=p.1) (y:=z.2),
    dist_nonneg (x:=p.1) (y:=w.1),dist_nonneg (x:=p.1) (y:=w.2)]

theorem four {X Y Z T : (ℕ → Ω) → ℂ} {p q z w : Ends} {D : ℝ}
    (h0 : LocalEntry W X p s r A)
    (h1 : LocalEntry W Y q s r B)
    (h2 : LocalEntry W Z z s r C)
    (h3 : LocalEntry W T w s r D)
    (hs : 0 < s) (hr : 1 ≤ r) :
    Distant s r (span₄ p q z w) (A*B*C*D) (fourth ν₀ X Y Z T) := by
  have hq : Cluster.cost (Fin 4) ≤ wireCost := by
    unfold wireCost
    linarith only [Cluster.cost_nonneg (Fin 2), Cluster.cost_nonneg (Fin 3),
      Cluster.cost_nonneg (Fin 4)]
  have hw : ∀ i, LocalEntry W (![X,Y,Z,T] i) (![p,q,z,w] i) s r (![A,B,C,D] i) := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have ht := cumulant ![X,Y,Z,T] ![p,q,z,w] ![A,B,C,D] hs hr (by simp) hq hw
    (outside₄ p q z w)
  rwa [Formal.ordered_four,show (∏ i, ![A,B,C,D] i) = A*B*C*D by
    simp [Fin.prod_univ_succ,mul_assoc]] at ht

end LocalEntry

end Warm

end Critical.Tangent.Cubic
