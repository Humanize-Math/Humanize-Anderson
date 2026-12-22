import Critical.SpatialFourthLaw
import Critical.SpatialFourthWide

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm
open scoped FixedMass Topology ContinuousMap
open Classical
local instance spatialFourthBothInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 840000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N L B c R γ H κ : ℝ} {q : Plan β}
  (m : Method q.setup)


/-- Simultaneous controls at comparable scales and at one microscopic scale. -/
def GoodLayout {s : Setup β} {τ : ℝ} (r : Mesh s N τ)
    (F : ℕ → C(UnitTorus,ℝ)) (k n : ℕ) (D C : ℝ) :=
  Cloud.CompactPast r F k n (2*((n+1)+1)) D ∧ ThinPrefix r F k (D+2) C

theorem spatial_windows (prof : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hH : 0 ≤ H)
    (hκ : 0 < κ) :
    ∃ (n : ℕ) (C γ₀ : ℝ), 0 ≤ C ∧ 0 < γ₀ ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
    ∀ᶠ N : ℝ in atTop,
    ∀ {i : Cutoff} {c x : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))
      (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)),
      let p := Locked.physical W φ m L B N i c x hG hn r
      Start φ (Seed.copy W 0) q.setup L B N i → |c-1| ≤ L/i.ε^2 →
      Principal (matrixKinetic G hG) → Regular p → ∀ {k : ℕ}, k ≤ r.k →
      (∀ j < k, p.trusted (supply P) j) → Cloud.LocalPrice W φ p k κ (H+10) →
      (supply P).real {z | ¬ GoodLayout r
        (m.masksAt W φ i r (matrixKinetic G hG) (matrixHeat G hG) hn c z)
        k n (Real.exp (γ*N)) C} ≤ 2*Real.exp (-H*N) := by
  obtain ⟨n,_,h⟩ := m.enlarged_past W φ prof hl hb hH hκ
  obtain ⟨γ₁,h₁,ha⟩ := h (2*((n+1)+1))
  obtain ⟨C,γ₂,hC,h₂,hu⟩ := m.thin_law W φ prof hl hb hH
  refine ⟨n,C,min γ₁ γ₂,hC,lt_min h₁ h₂,?_⟩
  intro γ hγ hh
  filter_upwards [ha hγ (le_min_iff.mp hh).1,hu hγ (le_min_iff.mp hh).2] with N hN hN'
  intro i c x G hG hn r p hp hm hd hv k hk ht hc
  have he := hN hG hn r hp hm hd hv ht hc
  have he' := hN' hG hn r hp hm hd hv hk ht
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add he he'))
  intro z hz
  exact not_and_or.mp hz

end Critical.Shield.Method
