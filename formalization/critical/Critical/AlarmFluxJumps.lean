import Critical.AlarmFluxJumpMoment

/-! Marked jumps on the mixed-scale probe. Multiplying the
normalized reading by the squared relative radius recovers
the natural inverse square of the large probing radius. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {T : ℝ}



section
variable {m}

def pulse (r : Scan.Track v) (j : ℕ) (R : ℝ) (ψ : Test) : Space Ω → ℝ :=
  fun z => (crossRadius v.p.r j/R)^2*observed (supply P) id (changeAt r j) ψ z
end

theorem jumps (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (htest : 0 ≤ T) :
    ∃ C N₀ : ℝ, 1 ≤ C ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : Scan.Track v) (j : ℕ), j < r.k →
      ∀ {R : ℝ}, crossRadius v.p.r j ≤ R → ∀ ψ : Test,
        (∀ u v, ‖ψ (u,v)‖ ≤ (T/R^2)*coarsePolynomialWeight R u) →
        Nonempty (Increment.Marked (supply P) (pulse r j R ψ) v.p.i.length (crossRadius v.p.r j/R) C 8) := by
  obtain ⟨H,b,N₁,hH,hb',htape⟩ := Mark.tape_changes (L := L) (B := B) W φ m h
  obtain ⟨A,hA,hM⟩ := Mark.jump_moments q
  obtain ⟨C,hC,hc⟩ := Mark.colored W φ m hl hb hb' hH htest hA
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
  have hvar := hm' r ho rfl hj hπ
  rw [he] at hvar
  unfold pulse
  rw [he]
  have hi := lt_of_le_of_lt (hj.trans_le r.prior) v.inside
  generalize hp : v.p = p at *
  obtain ⟨N,i,c,ξ,G,hG,hn',u,_,_,_,_,_,rfl⟩ := ho
  exact hc i u hi hlen' hw hu hr ht (ordinary hlen' _) F hF hlocal hvar ψ hψ


end Critical.Shield.Alarm.OffBall.Source.Mark

