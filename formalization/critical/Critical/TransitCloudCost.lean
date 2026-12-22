import Critical.TransitCloudScatter

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm
open scoped FixedMass Topology
local instance transitCloudCostInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 840000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N L B c R γ H κ : ℝ} {q : Plan β}
  (m : Method q.setup)

theorem compact_past (prof : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hH : 0 ≤ H)
    (hκ : 0 < κ) :
    ∃ J : ℕ, 0 < J ∧ ∀ d : ℕ, ∀ᶠ N : ℝ in atTop,
    ∀ {i : Cutoff} {c x : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))
      (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)),
      let p := physical W φ m L B N i c x hG hn r
      p.Origin W φ L B → ∀ {k : ℕ}, (∀ j < k, p.trusted (supply P) j) →
      Cloud.LocalPrice W φ p k κ (H+10) →
      (supply P).real {z | ¬ Cloud.CompactPast r
        (m.masksAt W φ i r (matrixKinetic G hG) (matrixHeat G hG) hn c z)
        k J d i.length} ≤ Real.exp (-H*N) := by
  obtain ⟨J,hJ,h⟩ := m.stopped_price W φ prof hl hb H hκ
  refine ⟨J,hJ,fun d => ?_⟩
  filter_upwards [h,Cloud.cost q.setup hH J (3+d),eventually_ge_atTop (4:ℝ)] with N hN hc h₁
  intro i c x G hG hn r p hp k ht hs
  have hi : N ≤ i.length := hp.start.low
  have hL := i.length_pos
  have hcount (j) (hj : j < r.k) : ((r.tiles j).n:ℝ) ≤ Real.exp (5*i.length) :=
    cell_count r j hj hl hb hi (by linarith only [h₁]) hp.start.offset q.setup.short
  let Y := m.active W φ i r B c (matrixKinetic G hG) (matrixHeat G hG) hn
  have he := Cloud.scattering_before r Y k J (by positivity : 0 < i.length^(3+d))
    (Real.exp_pos (-(H+9)*i.length)).le hcount (hN hG hn r hp ht hs)
  refine (measureReal_mono ?_).trans (he.trans (hc r i.length hi))
  intro z hz hsc
  exact hz (Cloud.compact_before r Y k J d (h₁.trans hi) (fun j y hy => ⟨y,rfl,hy⟩) hsc)


end Critical.Shield.Method
