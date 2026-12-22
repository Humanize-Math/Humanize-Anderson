import Critical.JointOffRoughGrid
import Critical.AlarmScaleExponent

/-! Peel the covariance at heat time one sixteenth. The point estimate
and its spatial modulus use two different smoothing times. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace
local instance scalePeelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {a z₁ T f : ℝ}

theorem peel_modulus (hA : 0 ≤ A) : ∃ D : ℝ, 0 ≤ D ∧ ∀ (x : ℝ), Real.exp x ≤ 1 →
    ∀ {b : ℝ}, 0 < b → ∀ V, KernelCost (half_pos (Force.peeling x)) (Real.exp x) A b V →
      Smooth (Force.peeling x) (Real.exp x) D V := by
  obtain ⟨C,hC,hHeat⟩ := exists_integral_abs_unitTorusHeat_firstDifference_le
    (by norm_num : (0:ℝ) < 1/32)
  refine ⟨A*C,by positivity,?_⟩
  intro x hw b hb V hk u v u' v' hu hv Q
  let w := Real.exp x
  have hw' : 0 < w := Real.exp_pos x
  have hs : 0 < 1/32*w^2 := by positivity
  have he : 1/32*w^2 = radiusTime x/16/2 := by unfold w radiusTime; ring
  have h₀ (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (he : s = t) :
      physicalHeatSmoothedKernel hs V = physicalHeatSmoothedKernel ht V := by subst t; rfl
  have hbase (u v) : ‖physicalHeatSmoothedKernel hs V (u,v)‖ ≤ A/w^6 := by
    rw [h₀ _ _ hs _ he,le_div_iff₀ (by positivity),mul_comm]
    exact (hk u v).trans (mul_le_of_le_one_right hA (edge_le_one hb hw' _ _))
  have hl := norm_physicalHeatSmoothedKernel_sub_le_L1_probes hs hs V u v u' v'
    (by positivity) hbase
  rw [h₀ _ _ (add_pos hs hs) (Force.peeling x) (by rw [he]; ring)] at hl
  letI : Fact (0 < (1:ℝ)/w) := ⟨by positivity⟩
  have hL : 2*Real.sqrt (4*(1/32)) ≤ 1/w := by
    refine le_trans ?_ ((le_div_iff₀ hw').mpr (by rw [one_mul]; exact hw) : (1:ℝ) ≤ 1/w)
    have h := Real.sqrt_le_iff.mpr (show 0 ≤ (1:ℝ)/2 ∧ 4*(1/32) ≤ (1/2:ℝ)^2 by norm_num)
    linarith only [h]
  have hUL := add_le_add (hHeat hw' hL u u' hu) (hHeat hw' hL v v' hv)
  refine (mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_left hUL
    (by positivity))) (by positivity : 0 ≤ w^6)).trans_eq ?_
  change w^6*(A/w^6*(C*(dist u u'/w)+C*(dist v v'/w))) = A*C*(dist u u'/w+dist v v'/w)
  field_simp
  ring

theorem peel_window (hf : 0 < f) (ha : 0 < a) :
    ∃ K N₀ : ℝ, 0 < K ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : v.Retained) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
      ∀ {z₁ : ℝ}, z₁ ≤ 1 →
        SmallPoints (supply P) (r.field j x) (Force.peeling x) (Real.exp x)
          v.p.i.length (roughThreshold f v.p.i.length 4) z₁ K a →
        RoughWindow (supply P) (r.field j x) (Force.peeling x) (Real.exp x)
          v.p.i.length (roughThreshold f v.p.i.length 4) z₁ (a/2) 1 := by
  obtain ⟨A,b,hA,hb,h⟩ := kernel_cost q (show (0:ℝ) < 1/16 by norm_num)
  obtain ⟨D,c,hD,hc,hd⟩ := kernel_cost q (show (0:ℝ) < 1/32 by norm_num)
  obtain ⟨E,hE,hs⟩ := peel_modulus hD
  obtain ⟨K,hK,hg⟩ := point_to_window hA hb hE hf ha
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  obtain ⟨M,hM⟩ := eventually_atTop.1 hg
  refine ⟨K,max M (2*N₀),hK,?_⟩
  intro s v ho hlen r j hj x hx z₁ hz₁ hp
  have hn : N₀ ≤ v.p.N := by linarith only [le_of_max_le_right hlen,ho.high]
  have h₂ := (interval m r hj hx).2
  have hj' := (hj.trans r.prior).trans_lt v.inside
  have hw : Real.exp x ≤ 1 :=
    le_of_sq_le_sq (by rw [one_pow]; exact h₂.trans (v.p.r.unit _ hj')) zero_le_one
  have hπ := (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le h₂)
    (by positivity : 0 ≤ 2*Real.pi)).trans ((hN₀ v.p.N hn v.p.i ho.start.low).patch v.p.r _ hj')
  have ht : 4*(radiusTime x/16) ≤ 1 := by
    unfold radiusTime
    linarith only [pow_le_one₀ (Real.exp_pos x).le hw (n := 2)]
  have he := h r ho hj hx hw hπ (Force.peeling x) (by unfold radiusTime; ring) ht
  have he' := hd r ho hj hx hw hπ (half_pos (Force.peeling x)) (by unfold radiusTime; ring)
    (by linarith only [ht])
  exact hM _ (le_of_max_le_left hlen) (Real.exp_pos x) hw (Force.peeling x) hz₁ he
    (fun z => hs x hw hc _ (he' z)) hp

end Critical.Shield.Alarm.OffBall.Source

namespace Critical.Shield.Alarm.Visit.Retained
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass OffBall.Source
open scoped FixedMass Topology InnerProductSpace
local instance scalePeelPathFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}

def Peel (r : v.Retained) (f z₁ K c : ℝ) : Prop :=
  ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    SmallPoints (supply P) (r.field j x) (Force.peeling x) (Real.exp x)
      v.p.i.length (roughThreshold f v.p.i.length 4) z₁ K c

end Critical.Shield.Alarm.Visit.Retained
