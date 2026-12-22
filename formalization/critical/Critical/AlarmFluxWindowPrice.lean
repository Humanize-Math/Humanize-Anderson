import Critical.AlarmFluxMixed
import Critical.AlarmFluxCell

/-! Testing a marked velocity when the ordinary field satisfies the
rough row bound. The mixed kernel uses exactly the same tape for both
factors. The deterministic bound is independent of the testing radius. -/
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

variable {A b H c γ D z₁ a S T : ℝ}

theorem mixed_test (hl : 0 ≤ L) (hb : 0 < B) (hγ : 0 < γ) (hd : 0 ≤ D)
    (hH : 0 ≤ H) (hc : 0 < c) (hz₁ : 0 < z₁) (ha : 0 < a) (hA : 1 ≤ A)
    (hs : 0 ≤ S) (htest : 0 ≤ T) :
    ∃ C K : ℝ, 1 ≤ C ∧ 0 ≤ K ∧
    ∀ {p : Course (Space Ω) m}, p.Origin W φ L B →
    ∀ {j}, j < p.r.k → 1 ≤ p.i.length →
    ∀ {w R : ℝ}, 0 < w → w ≤ 1 → w ≤ R → p.r.t j ≤ w^2 →
    ∀ {t : ℝ} (ht : 0 < t) (V : Space Ω → UnitTorusOperator) (G : Space Ω → Test),
    HasTape W φ m p j w H c (raw ht ∘ V) → HasTape W φ m p j w H c G →
    (∀ f, Measurable (fun z => V z f)) → (∀ z f g, ⟪V z f,g⟫_ℂ = ⟪f,V z g⟫_ℂ) →
    ∀ {z₀ : ℝ}, 0 ≤ z₀ → z₀ ≤ z₁ → z₀ ≤ S*Increment.small p.i.length 8 →
    RoughWindow (supply P) V ht w p.i.length z₀ z₁ a A →
    ∀ {M : Test}, Link M w D γ → ∀ ψ : Test,
      (∀ u v, ‖ψ (u,v)‖ ≤ (T/R^2)*coarsePolynomialWeight R u) →
      let X := fun z => (w/R)^2*observed (supply P) id
        (fun z => mixedSlot M (raw ht (V z)) (G z)) ψ z
      Nonempty (Increment.Marked (supply P) X p.i.length (w/R) C 8) ∧ ∀ z, |X z| ≤ K := by
  obtain ⟨H',c',hH',hc',hlocal⟩ := local_mixed hγ hc hd hH
  obtain ⟨E,hE,hmom⟩ := cross_moments hγ hc hd hH hz₁ ha hA hs
  obtain ⟨C,hC,hcost⟩ := Mark.colored W φ m hl hb hc' hH' htest hE
  obtain ⟨K,hK,hseen⟩ := seen (μ := supply P) hc'
  refine ⟨C,2*K*T*H',hC,by positivity,?_⟩
  intro p ho j hj hn w R hw hu hr ht' t ht V G hf hg hmeas hsym z₀ hz hzz hprice htail M hM ψ hψ X
  obtain ⟨F,hF,hFl,he⟩ := hf
  obtain ⟨G',hG,hGl,rfl⟩ := hg
  let Y := m.data W φ p.i p.r j
  let U := fun u => mixedSlot M (F u) (G' u)
  have he' (z) : F (Y z) = raw ht (V z) := (congrFun he z).symm
  have hm : Measurable (joint U) := cross_measurable hF hG M
  have hU : Source.Local U w H' c' := hlocal hw hM hFl hGl
  have hp : Moments (supply P) Y U w p.i.length E (1/Real.sqrt p.i.length) :=
    hmom ht hw hn hz hzz hmeas hsym htail (m.data_measurable W φ p.i p.r j) hF hG he'
      hFl.edges hGl.edges hprice hM
  have heX : X = fun z => (w/R)^2*observed (supply P) Y U ψ z := by
    unfold X
    simp_rw [← he']
    rfl
  rw [heX]
  refine ⟨?_,hseen hw (hw.trans_le hr) htest hH' ψ hψ hU Y⟩
  obtain ⟨N,i,c,ξ,G,hG,hn',u,_,_,_,_,_,rfl⟩ := ho
  exact hcost i u hj hn hw hu hr ht' (ordinary hn _) _ hm hU hp ψ hψ

end Critical.Shield.Alarm.OffBall.Source.Mark

