import FixedMass.PhysicalContinuationPrefixBounds
import FixedMass.PhysicalTerminalContinuationClockPrefix

/-! The historical continuation bounds hold on the same prefix laws and
strict log clock used by the ordinary cumulant estimates. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance physicalContinuationGeometricPrefixBoundsUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem physicalContinuationData_geometric_prefix_bounds
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {L m r₀ α B ε a S : ℝ} (hL : 0 ≤ L) (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (hB : 0 ≤ B)
    (ha : 1 < a) (strength C : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (fallback : ScreeningRadius)
    (hn : (n:ℝ)*Real.log a ≤ S) (hn' : S ≤ ((n+1:ℕ):ℝ)*Real.log a)
    (meanConstant tailConstant zMin zMax weakLower weakRate : ℝ) (rareRate : ℕ → ℝ)
    (momentBefore momentJump : ℕ → ℝ → Prop)
    {i : ℕ} (hi : i ≤ n) {u z c rate : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hz : z ∈ Icc zMin zMax) (hzLower : weakLower ≤ z)
    (hc : c ≤ tailConstant) (hc' : c ≤ weakRate)
    (hRate : ∀ j < i, rate ≤ rareRate j) :
    let ξ := φ.sample W ε
    let hξ := φ.measurable_sample W ε
    let U := clampedScreeningInitial hB strength ε C ξ hξ
    let f := (unitTorusConstantDomain : UnitTorusL2)
    let s := physicalTerminalShootingClock a S
    let t (j : ℕ) := (j:ℝ)*Real.log a
    let Q := physicalScreeningPrefixes q fallback
    let d := physicalContinuationData P L m hm hr₀ hα hB strength ε ξ hξ q s f
      meanConstant tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump C
    let T := s i+(s (i+1)-s i)*u
    let β (j : ℕ) := if j=i then T else t (j+1)
    d.History i → d.MeanPrefix i u → (∀ v ∈ Icc (0:ℝ) u, d.weakBefore i v) →
    (∀ j ≤ i, ∀ v ∈ Icc (t j) (β j),
      physicalOrdinaryRoughTail P L m hm hr₀ hα U (Q j) v z ≤ Real.exp (-(c*L*z^2)) ∧
      |physicalNormalizedMean P L m hm r₀ hB strength ε ξ hξ (Q j) f (C,v)| ≤ meanConstant*(coupling strength ε)^2) ∧
    (∀ j < i,
      (physicalScreeningProductLaw P L (Q j))
        {p | screeningEnergy m hm (Q (j+1) (Fin.last j))
          (physicalScreeningOnProduct m hm U (Q j)) p 0 < 5*(Q (j+1) (Fin.last j)).delta} ≤
        ENNReal.ofReal (Real.exp (-(rate*L)))) := by
  intro ξ hξ U f s t Q d T β hHistory hMean hWeak
  obtain ⟨_,_,hClock,hβ,_⟩ := physicalTerminalShootingClock_truncate ha hi hn hn' hu
  obtain ⟨hTail,hRare⟩ := physicalContinuationData_prefix_bounds P φ W hL hm hr₀ hα hB strength C q s
    (physicalTerminalShootingClock_monotone ha.le) meanConstant tailConstant zMin zMax weakLower weakRate rareRate
    momentBefore momentJump hi hu.1 hz hzLower hc hc' hHistory hMean hWeak
  constructor
  · intro j hj v hv
    have hQ : Q j = q ∘ Fin.castLE (hj.trans hi) :=
      physicalScreeningPrefixes_of_le q fallback (hj.trans hi)
    have hStart : t j = s j := hClock j hj
    have hv' : v ∈ Icc (s j) (if j=i then T else s (j+1)) :=
      ⟨hStart ▸ hv.1,(hβ j hj) ▸ hv.2⟩
    rw [hQ]
    exact hTail j hj v hv'
  · intro j hj
    have hjn := hj.trans_le hi
    have hQ : Q j = q ∘ Fin.castLE hjn.le := physicalScreeningPrefixes_of_le q fallback hjn.le
    have hLast : Q (j+1) (Fin.last j) = q ⟨j,hjn⟩ := by
      change physicalScreeningPrefixes q fallback (j+1) (Fin.last j) = _
      rw [physicalScreeningPrefixes_of_le q fallback hjn]
      exact congrArg q (Fin.ext rfl)
    have hh := hRare j hj
    rw [hQ,hLast]
    exact hh.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (hRate j hj) hL))))

end FixedMass
