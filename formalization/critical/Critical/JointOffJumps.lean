import Critical.JointOffTapeRead

/-! The tested jumps of the retained process satisfy the same
cell estimates as the smooth arc. Only the decision probabilities
strictly before the visit enter this argument. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {T : ℝ}

section
variable {m}

def pulse (r : v.Retained) (j : ℕ) (ψ : Test) : Space Ω → ℝ :=
  observed (supply P) id (changeAt r j) ψ

theorem pulse_eq (r : v.Retained) (j : ℕ) (ψ : Test) :
    let x := r.logRadius (j+1)
    pulse r j ψ = observed (supply P) id (raw (Force.eighth x) ∘
      (fun z => r.field (j+1) x z - r.field j x z)) ψ := by
  intro x
  have he : changeAt r j = raw (Force.eighth x) ∘
      (fun z => r.field (j+1) x z - r.field j x z) := by
    funext z
    ext ⟨u,v⟩
    simp only [Function.comp_apply,changeAt,ContinuousMap.sub_apply,raw,ContinuousMap.coe_mk,
      physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re,x]
  rw [pulse,he]

end

theorem jumps (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (htest : 0 ≤ T) (k : ℕ) :
    ∃ C N₀ : ℝ, 1 ≤ C ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : v.Retained) (j : ℕ), j < r.k →
      ∀ {R : ℝ}, crossRadius v.p.r j ≤ R → ∀ ψ : Test,
        (∀ u v, ‖ψ (u,v)‖ ≤ (T/R^2)*coarsePolynomialWeight R u) →
        Nonempty (Colored (supply P) v.p.i.length (crossRadius v.p.r j/R) C k (pulse r j ψ)) := by
  obtain ⟨H,b,N₁,hH,hb',htape⟩ := tape_changes (L := L) (B := B) W φ m h
  obtain ⟨A,hA,hM⟩ := jump_moments q
  obtain ⟨C,hC,hc⟩ := colored W φ m hl hb hb' hH htest hA k
  obtain ⟨N₂,hm⟩ := eventually_atTop.1 (hM.and (eventually_ge_atTop (1:ℝ)))
  obtain ⟨N₃,hfit⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  refine ⟨C,max N₁ (max N₂ (2*N₃)),hC,?_⟩
  intro s v ho hlen r j hj R hr ψ hψ
  obtain ⟨hn₁,hn⟩ := max_le_iff.mp hlen
  obtain ⟨hn₂,hn₃⟩ := max_le_iff.mp hn
  obtain ⟨hm',hlen'⟩ := hm _ hn₂
  have hj' := (hj.trans_le r.prior).trans v.inside
  have hπ := (hfit v.p.N (by linarith only [hn₃,ho.high]) v.p.i ho.start.low).patch v.p.r _ hj'
  have hw : 0 < crossRadius v.p.r j := Real.sqrt_pos.mpr (v.p.r.pos _)
  have hu : crossRadius v.p.r j ≤ 1 := Real.sqrt_le_one.mpr (v.p.r.unit _ hj')
  have ht : v.p.r.t (j+1) ≤ (crossRadius v.p.r j)^2 := (Real.sq_sqrt (v.p.r.pos _).le).ge
  obtain ⟨F,hF,hlocal,he⟩ := htape ho hn₁ r j hj
  have hvar := hm' r ho rfl hj hπ k
  rw [he] at hvar
  rw [pulse,he]
  have hi := lt_of_le_of_lt (hj.trans_le r.prior) v.inside
  generalize hp : v.p = p at *
  obtain ⟨N,i,c,ξ,G,hG,hn',u,_,_,_,_,_,rfl⟩ := ho
  exact hc i u hi hlen' hw hu hr ht F hF hlocal hvar ψ hψ

end Critical.Shield.Alarm.OffBall.Source
