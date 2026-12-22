import Critical.CutLayer
import Critical.MaskedCount
import Critical.ScreenRun

/-! A realized sequence of Bernoulli insertions and the counting endpoint
come from the same clipped operators. The initial reference need only be
elliptic in quadratic form. All subsequent increments are the actual
full-mask operators of the layers. -/
noncomputable section
namespace Critical.Modes
open PAM4D FixedMass Readout MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 950000

variable {Ω : Type*} [MeasurableSpace Ω]

namespace CutLayer
variable {n : ℕ} (l : CutLayer Ω n)

/-- The floor on M makes the change defined also beyond the last
insertion. Every active layer has M ≥ 24, so its amplitude is unchanged. -/
def full (ω : Ω) : Screen.Change l.t where
  σ := l.σ
  pos := l.pos
  Φ := l.Φ
  K := l.K (fun _ => true) ω
  mask := l.mask _ ω
  M := max 24 l.M
  large := le_max_left _ _

theorem full_U (ω : Ω) (hM : 24 ≤ l.M) : (l.full ω).U = l.U (fun _ => true) ω := by
  simp only [Screen.Change.U,full,max_eq_right hM,U]

theorem full_apply (ω : Ω) (hM : 24 ≤ l.M) (u : UnitTorusDomain) :
    (l.sample (fun _ => true)).A ω u = l.start.A ω u + (l.full ω).U (u:UnitTorusL2) := by
  rw [l.full_U ω hM,Sample.apply,Sample.apply]
  exact (add_assoc _ _ _).symm

theorem full_form (ω : Ω) (hM : 24 ≤ l.M) :
    Screen.form ((l.sample (fun _ => true)).A ω) =
      (l.full ω).add (Screen.form (l.start.A ω)) := by
  funext u
  rw [Screen.form,l.full_apply ω hM,inner_add_left,Complex.add_re,
    ← inner_conj_symm ((l.full ω).U u) (u:UnitTorusL2),Complex.conj_re]
  rfl

end CutLayer

variable {cells : ℕ → ℕ}

/-- The layer indexed by i acts at the new time, with its input already
containing the first i full-mask updates. -/
def layerTime (L : ∀ i, CutLayer Ω (cells i)) (τ : ℝ) : ℕ → ℝ
  | 0 => τ
  | i+1 => (L i).t

structure Run (L : ∀ i, CutLayer Ω (cells i)) (ω : Ω) (k : ℕ) (D δ B : ℝ) where
  τ : ℝ
  time : 0 < τ
  a : RealAxis.HeatSymbol
  positive : 0 < 10*δ
  small : 10*δ ≤ 1/8
  reference : ∀ j, a.ω j ≤ 3/2*massiveFrequency 1 j
  principal : ∀ u : UnitTorusDomain,
    3/4*(⟪bareDomainOperator 1 u,(u:UnitTorusL2)⟫_ℂ).re ≤
      (⟪(L 0).start.ref.D u,(u:UnitTorusL2)⟫_ℂ).re
  clipped : τ*‖(L 0).start.V ω‖ ≤ 1/8
  join : ∀ i < k, ((L i).sample (fun _ => true)).A ω = (L (i+1)).start.A ω
  amplitude : ∀ i < k, 24 ≤ (L i).M
  times : ∀ i < k, layerTime L τ i ≤ (L i).t ∧
    (L i).t ≤ (1+10*δ/2)*layerTime L τ i
  unit : ∀ i ≤ k, layerTime L τ i ≤ 1
  n : ℝ
  large : 0 < n ∧ 5120 ≤ (10*δ)*n^2 ∧ 8*(5*(10*δ)+40*(1/8)) ≤ n^2
  error : 16*(1/n^2+4*Real.exp (-(n^2)/3200))^2 ≤ 10*δ
  heatTime : ∀ i < k, (L i).σ = (L i).t/n^2
  inner : ∀ i < k, ∀ x y, dist x y ≤ Real.sqrt (L i).t/20 → (L i).χ (x,y) = 1
  outer : ∀ i < k, ∀ x y, Real.sqrt (L i).t/10 ≤ dist x y → (L i).χ (x,y) = 0
  geometry : ∀ i < k, Nonempty (Screen.Boxes ((L i).full ω) a
    (Screen.form ((L i).start.A ω)) (10*δ))
  final : δ/layerTime L τ k ≤ D
  fixed : ∀ i < k, (L i).start.ref.D = (L (i+1)).start.ref.D
  budget : 1/8 + τ * (∑ i ∈ Finset.range k, 4*(L i).M/(L i).t) ≤ B

namespace Run
variable {L : ∀ i, CutLayer Ω (cells i)} {ω : Ω} {k : ℕ} {D δ B : ℝ}
    (h : Run L ω k D δ B)

def t := layerTime L h.τ

theorem ht (i : ℕ) : 0 < h.t i := by
  cases i with
  | zero => exact h.time
  | succ i => exact (L i).time

def truncated (i : ℕ) (hi : i < k) : Screen.Truncated ((L i).full ω) h.n where
  time := h.heatTime i hi
  χ := (L i).χ
  measurable := (L i).measurable
  bound := (L i).range
  inner := h.inner i hi
  outer := h.outer i hi
  op := rfl

include h in
theorem close (i : ℕ) (hi : i < k) : ((L i).full ω).close (10*δ) := by
  have hh := (h.truncated i hi).estimate (L i).time h.large.1
  have hu : (L i).t ≤ 1 := h.unit (i+1) hi
  have hv := hh.trans (add_le_add (div_le_div_of_nonneg_right hu (sq_nonneg _)) le_rfl)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    (by norm_num : (0:ℝ) ≤ 16)).trans h.error

include h in
private theorem kinetic (u : UnitTorusDomain) :
    3/4*(⟪bareDomainOperator 1 u,(u:UnitTorusL2)⟫_ℂ).re -
      ‖(L 0).start.V ω‖*‖(u:UnitTorusL2)‖^2 ≤ Screen.form ((L 0).start.A ω) u := by
  let V := (L 0).start.V ω
  have hv : |(⟪V u,(u:UnitTorusL2)⟫_ℂ).re| ≤ ‖V‖*‖(u:UnitTorusL2)‖^2 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (V u) (u:UnitTorusL2)).trans ?_)
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (V.le_opNorm _) (norm_nonneg _)
  rw [Screen.form,Sample.apply,inner_add_left,Complex.add_re,sub_eq_add_neg]
  exact add_le_add (h.principal u) (abs_le.mp hv).1

include h in
theorem initial : Screen.Lower h.a (Screen.form ((L 0).start.A ω)) h.τ (3*(10*δ)) := by
  intro u
  have hv : ‖(L 0).start.V ω‖ ≤ (1/8)/h.τ :=
    (le_div_iff₀ h.time).mpr ((mul_comm _ _).trans_le h.clipped)
  have he : 3*(10*δ)/h.τ ≤ (1/2)/h.τ - (1/8)/h.τ := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [h.small]) h.time.le
  refine (mul_le_mul_of_nonneg_right he (Screen.mass_nn _)).trans ?_
  unfold Screen.level Screen.mass
  linarith only [Screen.initial_free h.time h.reference u,h.kinetic u,
    mul_le_mul_of_nonneg_right hv (sq_nonneg ‖(u:UnitTorusL2)‖)]

/-- The gap dynamics are on the input Hamiltonians themselves. At the
successor index the join substitutes exactly the full-mask sample. -/
def evolution : Screen.Evolution h.a (fun i => Screen.form ((L i).start.A ω))
    h.t (10*δ) k where
  L := ‖(L 0).start.V ω‖
  hd := h.positive
  small := by linarith only [h.small]
  ht := h.ht
  initial := h.initial
  kinetic u := by
    unfold Screen.mass
    linarith only [h.kinetic u,Screen.bare_nonneg u]
  change i := (L i).full ω
  close i hi := h.close i hi
  times := h.times
  update i hi := by
    rw [← h.join i hi]
    exact (L i).full_form ω (h.amplitude i hi)
  split i hi hg := by
    let b := (h.geometry i hi).some
    exact b.split (L i).time h.positive hg (fun j =>
      (h.truncated i hi).spread (b.core_meas j) (b.enlarged_meas j) (b.separation j))
  earlier i hi := by
    have hh (j) (hj : j ≤ i) : h.t (j+1) ≤ 2*h.t j :=
      (h.times j (hj.trans_lt hi)).2.trans (mul_le_mul_of_nonneg_right
        (by linarith only [h.small]) (h.ht j).le)
    exact Screen.Radii.earlier_sq (h.ht (i+1)) hh h.positive (norm_nonneg _)
      ((mul_comm _ _).trans_le h.clipped) (L i).pos.le
      h.large.1 h.large.2.1 h.large.2.2 (h.heatTime i hi).le

include h in
theorem potential_update (i : ℕ) (hi : i < k) :
    (L (i+1)).start.V ω = (L i).start.V ω + (L i).U (fun _ => true) ω := by
  let W := (L i).start.V ω + (L i).U (fun _ => true) ω
  have he : (UnitTorusDomain : Set UnitTorusL2) ⊆
      {u | (L (i+1)).start.V ω u = W u} := by
    intro u hu
    have hh := DFunLike.congr_fun (h.join i hi) (⟨u,hu⟩ : UnitTorusDomain)
    change (L i).start.ref.D ⟨u,hu⟩ + W u =
      (L (i+1)).start.ref.D ⟨u,hu⟩ + (L (i+1)).start.V ω u at hh
    rw [h.fixed i hi] at hh
    exact (add_left_cancel hh).symm
  apply ContinuousLinearMap.ext
  intro u
  exact closure_minimal he (isClosed_eq ((L (i+1)).start.V ω).continuous W.continuous)
    (torusFreeDomain_dense (L := 1) u)

include h in
theorem heat_bound (i : ℕ) (hi : i < k) : ‖(L i).Φ‖ ≤ 2 := by
  have hc : 16*‖massiveHeat 1 (L i).σ (L i).pos - (L i).Φ‖^2 ≤ 10*δ := h.close i hi
  have hu : ‖massiveHeat 1 (L i).σ (L i).pos - (L i).Φ‖ ≤ 1 := by
    nlinarith only [hc,h.small]
  rw [norm_sub_rev] at hu
  have hh : ‖massiveHeat 1 (L i).σ (L i).pos‖ ≤ 1 :=
    (massiveHeat_norm_le _).trans (freeHeatSymbol_le_one (L i).pos.le zero_le_one)
  linarith only [hh,hu,norm_sub_norm_le (L i).Φ (massiveHeat 1 (L i).σ (L i).pos)]

include h in
theorem increment (i : ℕ) (hi : i < k) :
    ‖(L i).U (fun _ => true) ω‖ ≤ 4*(L i).M/(L i).t := by
  refine (((L i).mask (fun _ => true) ω).correction_norm (L i).M (L i).t (L i).Φ).trans ?_
  have hp := div_nonneg (L i).amplitude (L i).time.le
  rw [abs_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h.heat_bound i hi) 2)
    hp).trans_eq (by ring)

/-- Only deterministic amplitudes and radii, together with the initial
clip and the joins on the common domain, enter the endpoint estimate. -/
theorem potential : ‖(L k).start.V ω‖ ≤ B/h.τ := by
  have hv (j : ℕ) (hj : j ≤ k) :
      ‖(L j).start.V ω‖ ≤ ‖(L 0).start.V ω‖ +
        ∑ i ∈ Finset.range j, 4*(L i).M/(L i).t := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [h.potential_update j hj,Finset.sum_range_succ,← add_assoc]
      exact (norm_add_le _ _).trans (add_le_add (ih (Nat.le_of_succ_le hj)) (h.increment j hj))
  apply (le_div_iff₀ h.time).mpr
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (hv k le_rfl) h.time.le).trans ?_
  rw [mul_add]
  exact (add_le_add h.clipped le_rfl).trans h.budget


/-- A fixed ratio lower bound on full steps gives a budget independent
of the number of layers. The final step may be arbitrarily short. -/
theorem geometric {τ M g : ℝ} (hτ : 0 < τ) (hm : 0 ≤ M) (hg : 0 < g)
    (hM : ∀ i < k, (L i).M ≤ M) (hstart : ∀ i < k, τ ≤ (L i).t)
    (grow : ∀ i, i+1 < k → (1+g)*layerTime L τ i ≤ (L i).t)
    (hB : 1/8 + 4*M/g + 4*M ≤ B) :
    1/8 + τ * (∑ i ∈ Finset.range k, 4*(L i).M/(L i).t) ≤ B := by
  let C := 4*M/g
  have hc : 0 ≤ C := by unfold C; positivity
  have hp (i) : 0 < layerTime L τ i := by
    cases i with
    | zero => exact hτ
    | succ i => exact (L i).time
  have hsum (j : ℕ) (hj : j < k) :
      (∑ i ∈ Finset.range j, 4*(L i).M/(L i).t) ≤ C/τ - C/layerTime L τ j := by
    induction j with
    | zero => simp [layerTime]
    | succ j ih =>
      have hj' := Nat.lt_of_succ_lt hj
      have hd : 4*(L j).M/(L j).t ≤ C/layerTime L τ j - C/(L j).t := by
        rw [le_sub_iff_add_le,← add_div,div_le_div_iff₀ (L j).time (hp j)]
        have hu : 4*(L j).M+C ≤ C*(1+g) := by
          rw [mul_add,mul_one,show C*g = 4*M from div_mul_cancel₀ _ hg.ne']
          linarith only [hM j hj']
        refine (mul_le_mul_of_nonneg_right hu (hp j).le).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (grow j hj) hc
      rw [Finset.sum_range_succ,layerTime]
      linarith only [ih hj',hd]
  change 1/8 + C + 4*M ≤ B at hB
  cases k with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,mul_zero,add_zero]
    linarith only [hB,hc,hm]
  | succ k =>
    have hk := Nat.lt_succ_self k
    have hu := (hsum k hk).trans (sub_le_self _ (div_nonneg hc (hp _).le))
    have hv : 4*(L k).M/(L k).t ≤ 4*M/τ :=
      (div_le_div_of_nonneg_right (show 4*(L k).M ≤ 4*M by linarith only [hM k hk])
        (L k).time.le).trans (div_le_div_of_nonneg_left (by positivity) hτ (hstart k hk))
    rw [Finset.sum_range_succ]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hu hv) hτ.le)).trans ?_
    rw [mul_add,mul_div_cancel₀ _ hτ.ne',mul_div_cancel₀ _ hτ.ne',← add_assoc]
    exact hB


def ending (h : Run L ω k D δ B) : Sample.Ending (L k).start ω D δ B where
  a := h.a
  last := k
  t := h.t
  A i := (L i).start.A ω
  evolution := h.evolution
  endpoint := rfl
  endtime := h.unit k le_rfl
  final := h.final
  potential := h.potential

end Run
end Critical.Modes
