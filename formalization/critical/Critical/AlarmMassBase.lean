import Critical.AlarmMassStart
import Critical.AlarmMassSharp

/-! Initial charge on a retained course. The chosen tape inverse
agrees by uniqueness with the very inverse used for the scalar
variance. No fresh choice of spectrum or realization is made. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {κ c D H : ℝ}

def Mass.Slope (δ κ : ℝ) : Prop :=
  0 < κ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
    ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      (p : Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ),
      Decay.Prepared p.U w heatCost → p.Transfer w κ

theorem Mass.slope {δ : ℝ} (hd : 0 < δ) : ∃ κ, Slope δ κ :=
  matrix_transfer hd (by unfold heatCost; positivity)

def Course.Born (p : Course (Space Ω) m)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B c : ℝ) : Prop :=
  ∃ (N : ℝ) (i : Cutoff) (x : ℝ) (G : KineticMatrix)
    (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ))
    (r : Mesh q.setup N (micro L B i)),
    Fits q.setup N ⌊i.length⌋₊ m.width.B ∧ Start φ (Seed.copy W 0) q.setup L B N i ∧
      Seed.Principal (matrixKinetic G hG) ∧ |c-1| ≤ L/i.ε^2 ∧ |x| ≤ 2*β/1000 ∧
      p = physical W φ m L B N i c x hG hn r

variable {p : Course (Space Ω) m}

theorem Course.Born.origin (h : p.Born W φ L B c) : p.Origin W φ L B := by
  obtain ⟨N,i,x,G,hG,hn,r,h⟩ := h
  exact ⟨N,i,c,x,G,hG,hn,r,h⟩

theorem Course.Origin.born (h : p.Origin W φ L B) : ∃ c, p.Born W φ L B c := by
  obtain ⟨N,i,c,x,G,hG,hn,r,h⟩ := h
  exact ⟨c,N,i,x,G,hG,hn,r,h⟩

private theorem inverse_time {a : RealAxis.HeatSymbol} {U : Hamiltonian}
    {R : UnitTorusOperator} {t s : ℝ} (he : t = s)
    (hi : IsDomainInverse (Local.op a U t) R) : IsDomainInverse (Local.op a U s) R :=
  he ▸ hi

theorem Course.Born.initial (h : p.Born W φ L B c) (hk : Slope (10*q.setup.δ) κ)
    (hj : 0 < p.r.k) (hπ : 2*Real.pi*Real.sqrt p.τ ≤ 1)
    (hD : ∀ x, ‖initialNoiseTest φ p.i.positive x‖ ≤ D/p.i.ε^2)
    (hH : 8 ≤ H) (hpad : 8*m.padding φ p.i p.r 0 ≤ H*Real.sqrt p.τ)
    (T : Space Ω → ℝ)
    (hT : ∀ z, ∃ R : UnitTorusOperator,
      IsDomainInverse (Local.op p.a ((p.pre 0).A z) p.τ) R ∧
      T z = (⟪(p.pre 0).V z unitVector,R ((p.pre 0).V z unitVector)⟫_ℂ).re) :
    ∃ c₀ : ℝ, (∫ z, (T z-c₀)^2 ∂(supply P)) ≤
      baseCost (10*q.setup.δ) κ (Real.sqrt p.τ) H p.i c D := by
  obtain ⟨N,i,x,G,hG,hn,r,fit,start,hp,hm,_,rfl⟩ := h
  let w := Real.sqrt (micro L B i)
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  have hw : 0 < w := Real.sqrt_pos.mpr (micro_pos start.hl start.hb i)
  have he : w^2 = micro L B i := Real.sq_sqrt (micro_pos start.hl start.hb i).le
  have hu : w ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [one_pow,he,← r.start]
    exact r.unit _ (Nat.zero_le _)
  have hh : r.t 0 = w^2 := r.start.trans he.symm
  have hb := base_clipped i B c d 0 start.hl start.hb hm
  obtain ⟨e,he₁,_,he₂⟩ := snapshots i m r B c hn 0 hG fit start.good hp hb hj hw hh.le
    (hh.ge.trans (r.step _ hj).1)
  have hs (u) : (e u).U = (base i B c d 0).V u := he₁ u
  have ha (u) : StartSite (e u) κ := by
    refine ⟨hw,hu,mul_pos (by norm_num) q.setup.pos,hk.1,
      hk.2 hw hu hπ hG (e u) (he₂ u),?_,?_⟩
    · rw [hs]
      exact ⟨clampedPotential B i.strength i.ε (u 0) -
        ContinuousMap.const UnitTorus ((c-1:ℝ):ℂ),rfl⟩
    · rw [hs,he]
      exact hb u
  have ht (z) : T z = initialSquare (e (m.data W φ i r 0 z)) := by
    let u := m.data W φ i r 0 z
    let d₀ := sample φ (Seed.copy W 0) B i c d
    obtain ⟨R,hR,ht⟩ := hT z
    have hu : (e u).U = d₀.V z := hs u
    have hi := snapshot_inverse (z := z) d₀ (e u) rfl hu
    have hr : R = (e u).step.R := hR.unique (inverse_time he hi)
    change T z = (⟪d₀.V z unitVector,R (d₀.V z unitVector)⟫_ℂ).re at ht
    rw [hr,← hu] at ht
    exact ht
  simp_rw [ht]
  exact initial_cost W φ i m r c e hj start.hb.le hD hH hpad hs ha (cover hw).some

theorem Visit.Retained.initial_charge (r : v.Retained) (h : v.p.Origin W φ L B)
    (hb : v.p.Born W φ L B c) (hk : Slope (10*q.setup.δ) κ)
    (hπ : 2*Real.pi*Real.sqrt v.p.τ ≤ 1)
    (hD : ∀ x, ‖initialNoiseTest φ v.p.i.positive x‖ ≤ D/v.p.i.ε^2)
    (hH : 8 ≤ H) (hpad : 8*m.padding φ v.p.i v.p.r 0 ≤ H*Real.sqrt v.p.τ) :
    ∃ c₀ : ℝ, (∫ z, (r.quadratic h z-c₀)^2 ∂(supply P)) ≤
      baseCost (10*q.setup.δ) κ (Real.sqrt v.p.τ) H v.p.i c D := by
  refine hb.initial hk (lt_of_le_of_lt (Nat.zero_le _) v.inside) hπ hD hH hpad _ ?_
  intro z
  let e := r.medium h (Nat.zero_le r.k) r.start_left z
  have hu : e.U = (v.p.pre 0).V z := (r.medium_eq h (Nat.zero_le _) r.start_left z).1
  have hτ : 0 < v.p.τ := v.p.r.start ▸ v.p.r.pos 0
  have ht : radiusTime (r.logRadius 0) = v.p.τ := by
    rw [radiusTime,r.log_first,Real.exp_log (Real.sqrt_pos.mpr hτ),Real.sq_sqrt hτ.le]
  have hi := snapshot_inverse (z := z) (v.p.pre 0) e rfl hu
  refine ⟨e.step.R,inverse_time ht hi,?_⟩
  rw [← hu]
  rfl

end Critical.Shield.Alarm
