import Critical.SpatialFourthExpense
import Critical.AnnulusFrozenPast

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm
open scoped FixedMass Topology ContinuousMap
open Classical
local instance spatialFourthWideInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 840000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N L B c R γ H κ : ℝ} {q : Plan β}
  (m : Method q.setup)

theorem enlarged_past (prof : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hH : 0 ≤ H)
    (hκ : 0 < κ) :
    ∃ J : ℕ, 0 < J ∧ ∀ d : ℕ, ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ → ∀ᶠ N : ℝ in atTop,
    ∀ {i : Cutoff} {c x : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))
      (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)),
      let p := Locked.physical W φ m L B N i c x hG hn r
      Start φ (Seed.copy W 0) q.setup L B N i → |c-1| ≤ L/i.ε^2 →
      Principal (matrixKinetic G hG) → Regular p → ∀ {k : ℕ}, (∀ j < k, p.trusted (supply P) j) →
      Cloud.LocalPrice W φ p k κ (H+10) →
      (supply P).real {z | ¬ Cloud.CompactPast r
        (m.masksAt W φ i r (matrixKinetic G hG) (matrixHeat G hG) hn c z)
        k J d (Real.exp (γ*N))} ≤ Real.exp (-H*N) := by
  obtain ⟨J,hJ,h⟩ := m.locked_price W φ prof hl hb H hκ
  refine ⟨J,hJ,fun d => ?_⟩
  have hd := Cloud.toll_pos J (3+d)
  refine ⟨4/(Cloud.toll J (3+d):ℝ),by positivity,?_⟩
  intro γ hγ he
  have hh : (Cloud.toll J (3+d):ℝ)*γ ≤ 4 := (le_div_iff₀' hd).mp he
  have hx : Tendsto (fun N => Real.exp (γ*N)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hγ)
  filter_upwards [h,Cloud.exponential_fee q.setup hH J (3+d) hγ hh,eventually_ge_atTop (4:ℝ),
    hx.eventually (eventually_ge_atTop 4)] with N hN hc h₁ hl'
  intro i c x G hG hn r p hp hm hd hv k ht hs
  have hi : N ≤ i.length := hp.low
  have hcount (j) (hj : j < r.k) : ((r.tiles j).n:ℝ) ≤ Real.exp (5*i.length) :=
    cell_count r j hj hl hb hi (by linarith only [h₁]) hp.offset q.setup.short
  let Y := m.active W φ i r B c (matrixKinetic G hG) (matrixHeat G hG) hn
  have he := Cloud.scattering_before r Y k J (by positivity : 0 < Real.exp (γ*N)^(3+d))
    (Real.exp_pos (-(H+9)*i.length)).le hcount (hN hG hn r hp hm hd hv ht hs)
  refine (measureReal_mono ?_).trans (he.trans (hc r i.length hi _ _
    (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) (by positivity)
    (le_add_of_nonneg_right (by norm_num))))
  intro z hz hsc
  exact hz (Cloud.compact_before r Y k J d hl' (fun j y hy => ⟨y,rfl,hy⟩) hsc)



end Critical.Shield.Method
