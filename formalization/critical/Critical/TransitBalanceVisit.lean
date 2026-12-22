import Critical.TransitBalanceBound
import Critical.AlarmWideMean

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance transitBalanceVisitInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


theorem reduce_cost_rate {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
    {z₁ a f : ℝ} (h : m.Profiles)
    (hor : ∀ n, (v n).p.Origin W φ L B) (hlen : Tendsto (length v) atTop atTop)
    (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < a) (hf : 0 < f)
    (hp : PointEstimates v f z₁ a) (b : ∀ n, Scan.Base (v n))
    {ρ : ℝ} (hρ : ρ < 1/2)
    (hs : Tendsto (fun n => (length v n)^ρ * previousCost (v n) (b n).p) atTop (𝓝 0)) :
    Tendsto (fun n => (length v n)^ρ * driftCost (v n)) atTop (𝓝 0) := by
  obtain ⟨K,C,N,hK,hC,hc⟩ := Mark.slow (L := L) (B := B) W φ m h hz₁ hu ha hf
  have hh := hs.add ((short_cost q C hρ).comp hlen)
  rw [add_zero] at hh
  refine squeeze_zero' (.of_forall fun n => mul_nonneg
    (Real.rpow_nonneg (v n).p.i.length_pos.le ρ) (Finset.sum_nonneg
    (fun j hj => cost_nonneg (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))) ?_ hh
  filter_upwards [hlen.eventually_ge_atTop N,hp _ hK] with n hn hm
  simp only [Function.comp_apply,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (v n).p.i.length_pos.le ρ)
  exact total_bound (hor n) (b n) hC (fun j hj x hx =>
    hc (hor n) hn (full (v n)) j hj x hx (hm j hj x hx))


end Critical.Shield.Alarm.OffBall.Source.Mark

namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance transitBalanceVisitPathInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}
  {a : Course (Space Ω) m} {H M : ℝ}
open Alarm.Mass Alarm.Mass.Force Set OffBall.Source.Scan


namespace Half
variable {A ρ : ℝ}

theorem steps (h : a.Origin W φ L B) : 0 < a.r.k := by
  obtain ⟨N,i,c,x,G,hG,hn,r,_,hs,_,_,_,rfl⟩ := h
  change 0 < r.k
  have hp : 0 ≤ N := by linarith only [hs.high,i.length_pos]
  have hm : β*N ≤ i.length := (mul_le_of_le_one_left hp q.short).trans hs.low
  have hl : micro L B i < Real.exp (-2*β*N) := by
    refine (div_le_self (Real.exp_pos _).le
      (show 1 ≤ 8*(L+B+1) by linarith only [hs.hl,hs.hb])).trans_lt
      (Real.exp_lt_exp.mpr ?_)
    linarith only [hm,Nat.lt_floor_add_one i.length]
  by_contra! hz
  have he := r.stop
  rw [Nat.eq_zero_of_le_zero hz,r.start] at he
  exact hl.ne he

theorem terminal_visit (h : a.Origin W φ L B) (ha : scope a)
    (ht : priorSafe a P a.r.k) :
    ∃ b : Visit (law P : Measure (Space Ω)) scope, b.p = a ∧ b.j+1 = a.r.k ∧
      b.Trusted ∧ b.p.safe (law P : Measure (Space Ω)) b.j := by
  let j := a.r.k-1
  have he : j+1 = a.r.k := Nat.sub_add_cancel (steps h)
  have hj : j < a.r.k := he.le
  let u := (a.r.tiles j).label 0
  refine ⟨⟨a,ha,j,hj,u,fun i hi => (ht i (hi.trans hj)).safe⟩,rfl,he,?_,(ht j hj).safe⟩
  exact fun i hi => ht i (hi.trans hj)

/-- The only remaining marked clock error is integrated over the
retained arcs. All earlier jumps and the final full insertion are paid separately. -/
def LateCost (P : ProbabilityMeasure Ω) (scope : Course (Space Ω) m → Prop) (ρ : ℝ) : Prop :=
  ∀ v : ℕ → Visit (law P : Measure (Space Ω)) scope,
    Tendsto (length v) atTop atTop → (∀ n, (v n).Trusted) →
    (∀ n, (v n).j+1 = (v n).p.r.k) →
    (∀ n, |(v n).p.x| ≤ 1/Real.sqrt (length v n)) →
    ∀ step : ∀ n, (v n).Retained,
      Tendsto (fun n => (length v n)^ρ * Mark.previousCost (v n) (step n).k) atTop (𝓝 0)

theorem weighted (h : SurveyRange W φ m L B J scope rates e) (hρ : ρ < 1/2)
    (hd : LateCost P scope ρ) (hm : m.Profiles)
    (hv : Tendsto (length v) atTop atTop) (ha : ∀ n, (v n).Trusted)
    (hj : ∀ n, (v n).j+1 = (v n).p.r.k) (hx : ∀ n, |(v n).p.x| ≤ 1/Real.sqrt (length v n)) :
    ∃ᶠ n in atTop, (length v n)^ρ * Mark.driftCost (v n) / (β/6)^(1/4:ℝ) ≤ 1/32 := by
  obtain ⟨p,hp,ht⟩ := h.points
  have hh (ξ : ℕ → ℕ) (hr : StrictMono ξ) (b : ∀ n, Scan.Base (v (ξ n)))
      (hs : Tendsto (fun n => (length v (ξ n))^ρ * Mark.previousCost (v (ξ n)) (b n).p)
        atTop (𝓝 0)) :
      ∃ᶠ n in atTop, (length v n)^ρ * Mark.driftCost (v n) / (β/6)^(1/4:ℝ) ≤ 1/32 := by
    let u := v ∘ ξ
    have hu : Tendsto (length u) atTop atTop := hv.comp hr.tendsto_atTop
    have h₀ (n) : (u n).Trusted := ha (ξ n)
    have ho (n) := h.origin _ (u n).allowed
    have he := (Mark.reduce_cost_rate hm ho hu p.top hp p.rate p.strength (ht u hu h₀) b hρ hs).div_const
      ((β/6)^(1/4:ℝ))
    rw [zero_div] at he
    exact hr.tendsto_atTop.frequently (he.eventually (ge_mem_nhds
      (by norm_num : (0:ℝ) < 1/32))).frequently
  by_cases hu : ∃ᶠ n in atTop, (v n).site.microscopic
  · obtain ⟨ξ,hr,hi⟩ := extraction_of_frequently_atTop hu
    apply hh ξ hr (fun n => Scan.Base.micro (hi n))
    simp only [Scan.Base.micro,Mark.previousCost,Finset.range_zero,Finset.sum_empty,mul_zero]
    exact tendsto_const_nhds
  obtain ⟨ξ,hr,hi⟩ := extraction_of_frequently_atTop (not_frequently.mp hu).frequently
  let u := v ∘ ξ
  have h₀ (n) := h.origin _ (u n).allowed
  let step n := Classical.choice (Visit.after_start (v := u n) (h₀ n).regular (hi n))
  exact hh ξ hr (fun n => Scan.Base.grain (step n)) (hd u (hv.comp hr.tendsto_atTop)
    (fun n => ha (ξ n)) (fun n => hj (ξ n)) (fun n => hx (ξ n)) step)

end Half
end Critical.Shield.Method

