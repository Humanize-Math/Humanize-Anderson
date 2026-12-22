import Critical.LocalRefreshRegion
import Critical.LocalRefreshSample
import Critical.LocalMaskScale
import Critical.LocalUpperTests

/-! Exact exterior equality of the two toggled operators with the
reference. Input agreement forces agreement of all earlier amplitudes
away from the changed ball. Only one more cut heat kernel is needed
for equality as vectors on exterior-supported inputs. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

variable {x : UnitTorus} {R : ℝ} {u v : Tape j}

private theorem identical_paint (hn' : 1 ≤ n) (k : ℕ)
    (h : AgreeOn ((m.startAt i r B c d a hn j k).A u) ((m.startAt i r B c d a hn j k).A v)
      x (R + m.reach n (Real.sqrt (r.t (k+1)))))
    {z : UnitTorus} (hz : z ∈ testing (R + Real.sqrt (r.t (k+1))) x)
    (hu : ∀ l, (u l z).re = (v l z).re) :
    let p := (m.replay r a j n).paint r hn (base i B c d j)
    p.m k u z = p.m k v z := by
  intro p
  unfold p
  rw [Rule.equation]
  apply Choice.mask_local (m.test r a n k (m.startAt i r B c d a hn j k)) m.d _
    (jitter r j n k)
  · simp only [jitter,ContinuousMap.comp_apply,ContinuousMap.coe_mk,hu]
  · intro y hy
    change dist z x ≤ R + Real.sqrt (r.t (k+1)) at hz
    exact m.choice_local r a hn' k _ h y
      (by linarith only [dist_triangle y z x,hz,hy,dist_comm y z])

private theorem identical_start (hn' : 1 ≤ n) (k : ℕ)
    (h : ∀ l, ∀ z ∈ testing (R + m.cost r n k) x, (u l z).re = (v l z).re) :
    AgreeOn ((m.startAt i r B c d a hn j k).A u) ((m.startAt i r B c d a hn j k).A v) x R := by
  induction k generalizing R with
  | zero =>
    rw [cost,Finset.range_zero,Finset.sum_empty,add_zero] at h
    exact matchOn.base h i B c d
  | succ k ih =>
    let w := Real.sqrt (r.t (k+1))
    have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
    have hr : R + m.cost r n (k+1) = R + m.reach n w + m.cost r n k := by
      rw [m.cost_step]; unfold w; ring
    rw [hr] at h
    have hh := ih h
    apply (m.replay r a j n).update_local r hn (base i B c d j) k
      (hh.mono (le_add_of_nonneg_right (hw.le.trans (m.reach_large hn' hw))))
    intro z hz
    apply m.identical_paint i r B c d a hn j hn' k hh hz
    intro l
    have hc : 0 ≤ m.cost r n k := Finset.sum_nonneg fun i _ =>
      (Real.sqrt_nonneg _).trans (m.reach_large hn' (Real.sqrt_pos.mpr (r.pos (i+1))))
    exact h l z (Metric.closedBall_subset_closedBall
      ((add_le_add_left (m.reach_large hn' hw) R).trans (le_add_of_nonneg_right hc)) hz)


private theorem identical_panel (hn' : 1 ≤ n) (hj : j < r.k) (k : ℕ) (hk : k ≤ j)
    (he : ∀ b, ∀ z, R < dist z x → u b z = v b z)
    (z : UnitTorus) (hz : R + m.dependency*n*Real.sqrt (r.t (j+1)) < dist z x) :
    (m.panel i r B c d a hn j k).m u z = (m.panel i r B c d a hn j k).m v z := by
  let w := Real.sqrt (r.t (j+1))
  have hd : 0 ≤ m.dependency*n*w :=
    mul_nonneg (mul_pos m.dependency_pos hn).le (Real.sqrt_nonneg _)
  have hc : m.reach n (Real.sqrt (r.t (k+1))) + m.cost r n k ≤ m.dependency*n*w := by
    rw [add_comm,← m.cost_step]
    exact (m.cost_bound r hn _ (hk.trans_lt hj)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (r.increasing (Nat.succ_le_succ hk) hj))
        (mul_pos m.dependency_pos hn).le)
  apply m.identical_paint i r B c d a hn j hn' k (R := 0) (x := z) (u := u) (v := v)
  · apply m.identical_start i r B c d a hn j hn' k
    intro b y hy
    change dist y z ≤ 0 + m.reach n (Real.sqrt (r.t (k+1))) + m.cost r n k at hy
    exact congrArg Complex.re (he b y
      (by unfold w at hc; linarith only [hc,hz,hy,dist_comm z y,dist_triangle z y x]))
  · rw [zero_add]
    exact Metric.mem_closedBall_self (Real.sqrt_nonneg _)
  · intro l
    exact congrArg Complex.re (he l z ((le_add_of_nonneg_right hd).trans_lt hz))

private theorem identical_correction (hn' : 1 ≤ n) (hj : j < r.k) (k : ℕ) (hk : k ≤ j)
    (he : ∀ b, ∀ z, R < dist z x → u b z = v b z)
    (D : ℝ) (hD : R + m.dependency*n*Real.sqrt (r.t (j+1)) ≤ D)
    (X Y : Cells.Mask (r.tiles k).n)
    (hm : ∀ z, D < dist z x → X ((r.tiles k).label z) = Y ((r.tiles k).label z))
    (f : UnitTorusL2)
    (hf : ∀ᵐ z ∂(volume : Measure UnitTorus), dist z x ≤ D+Real.sqrt (r.t (j+1)) → f z = 0) :
    (m.staged i r B c d a hn j k).U X u f = (m.staged i r B c d a hn j k).U Y v f := by
  let l := m.staged i r B c d a hn j k
  let p := m.panel i r B c d a hn j k
  let w := Real.sqrt (r.t (j+1))
  have ht : Screen.Truncated (l.full u) n :=
    ⟨rfl,_,l.measurable,l.range,χ_inner (r.pos _),χ_outer (r.pos _),rfl⟩
  have hs : MeasurableSet ((testing (D+w) x)ᶜ) := measurableSet_closedBall.compl
  have hh : MeasurableSet ((testing D x)ᶜ) := measurableSet_closedBall.compl
  have hr : ∀ z ∉ (testing D x)ᶜ, ∀ y ∈ (testing (D+w) x)ᶜ,
      Real.sqrt l.t / 10 ≤ dist z y := by
    intro z hz y hy
    have hz' : dist z x ≤ D := not_not.mp hz
    have hy' : D+w < dist y x := lt_of_not_ge hy
    change Real.sqrt (r.t (k+1)) / 10 ≤ dist z y
    have hw : Real.sqrt (r.t (k+1)) ≤ w := Real.sqrt_le_sqrt (r.increasing (Nat.succ_le_succ hk) hj)
    linarith only [dist_triangle y z x,dist_comm y z,hz',hy',hw,Real.sqrt_nonneg (r.t (k+1))]
  have hf' : ∀ᵐ z ∂(volume : Measure UnitTorus), z ∉ (testing (D+w) x)ᶜ → f z = 0 :=
    hf.mono fun _ h h₀ => h (not_not.mp h₀)
  have hv := (ht.spread hs hh hr).vanish f hf'
  have heq : p.K X u (l.Φ f) = p.K Y v (l.Φ f) := by
    apply Lp.ext
    filter_upwards [hv,p.apply_ae X u (l.Φ f),p.apply_ae Y v (l.Φ f)] with z hz hu hv'
    rw [hu,hv']
    by_cases hz' : D < dist z x
    · have h₁ : X (p.label z) = Y (p.label z) := hm z hz'
      have h₂ : p.m u z = p.m v z :=
        m.identical_panel i r B c d a hn j hn' hj k hk he z (hD.trans_lt hz')
      rw [h₁,h₂]
    · have h₀ : l.Φ f z = 0 := hz fun h => h (not_lt.mp hz')
      simp [h₀]
  exact congrArg (fun y : UnitTorusL2 => ((l.M/l.t:ℝ):ℂ) • l.Φ.adjoint y) heq

/-- Exterior equality at any specified radius satisfying the propagation
budget. The equality holds for vectors in L², without a domain hypothesis. -/
theorem exterior (hn' : 1 ≤ n) (hj : j < r.k) (t : Fin (r.tiles j).n)
    (he : ∀ b, ∀ z, R < dist z ((r.tiles j).center t) → u b z = v b z)
    (hR : Real.sqrt (r.t (j+1)) ≤ R)
    (X : Cells.Mask (r.tiles j).n) (γ : Bool) (f : UnitTorusL2)
    (hf : ∀ᵐ z ∂(volume : Measure UnitTorus),
      dist z ((r.tiles j).center t) ≤ R + m.cellRadius r n j → f z = 0) :
    let l := m.staged i r B c d a hn j j
    (l.sample (Function.update X t γ)).V u f = (l.sample X).V v f := by
  let y := (r.tiles j).center t
  let w := Real.sqrt (r.t (j+1))
  let D := R + m.dependency*n*w
  have hd : R ≤ D := le_add_of_nonneg_right
    (mul_nonneg (mul_pos m.dependency_pos hn).le (Real.sqrt_nonneg _))
  have hf' : ∀ᵐ z ∂(volume : Measure UnitTorus), dist z y ≤ D+w → f z = 0 := by
    rw [show D+w = R + m.cellRadius r n j by unfold D w cellRadius; ring]
    exact hf
  have hv : ∀ k ≤ j, (m.staged i r B c d a hn j k).start.V u f =
      (m.staged i r B c d a hn j k).start.V v f := by
    intro k hk
    induction k with
    | zero =>
      let V (t : Tape j) := clampedPotential B i.strength i.ε (t 0) -
        ContinuousMap.const UnitTorus ((c-1:ℝ):ℂ)
      have hh : torusMultiplication (V u) f = torusMultiplication (V v) f := by
        apply Lp.ext
        filter_upwards [hf',torusMultiplication_coe (V u) f,
          torusMultiplication_coe (V v) f] with z hz hu hv
        rw [hu,hv]
        rcases le_or_gt (dist z y) R with h₀|h₀
        · rw [hz (h₀.trans (hd.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))),
            mul_zero,mul_zero]
        · simp only [V,ContinuousMap.sub_apply,clampedPotential,ContinuousMap.coe_mk,
            he 0 z h₀]
      exact congrArg Neg.neg hh
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      exact congrArg₂ (· + ·) (ih hk') (m.identical_correction i r B c d a hn j hn' hj k hk'
        he D le_rfl (fun _ => true) (fun _ => true) (fun _ _ => rfl) f hf')
  intro l
  refine congrArg₂ (· + ·) (hv j le_rfl) (m.identical_correction i r B c d a hn j hn' hj j le_rfl
    he D le_rfl (Function.update X t γ) X ?_ f hf')
  intro z hz
  have hh : (r.tiles j).label z ≠ t := by
    intro h
    rw [← h] at hz
    exact not_lt.mpr (((r.tiles j).near z).trans (hR.trans hd)) hz
  exact Function.update_of_ne hh _ _

/-- Almost sure joint assertion for all Bernoulli masks and both
forced states in a single cell. -/
theorem refresh_exterior (hn' : 1 ≤ n) (hj : j < r.k) (t : Fin (r.tiles j).n)
    {ρ : ℝ} (hρ : 2*(m.cellRadius r n j + m.padding φ i r j) ≤ ρ) :
    let l := m.staged i r B c d a hn j j
    ∀ᵐ p ∂twin P, ∀ X : Cells.Mask (r.tiles j).n, ∀ γ : Bool, ∀ f : UnitTorusL2,
      (∀ᵐ z ∂(volume : Measure UnitTorus), dist z ((r.tiles j).center t) ≤ ρ → f z = 0) →
      (l.sample (Function.update X t γ)).V (m.refresh W φ i r j t n p) f =
        (l.sample X).V (m.raw W φ i r j p.1) f := by
  intro l
  have hh : Real.sqrt (r.t (j+1)) ≤ m.cellRadius r n j := by
    rw [cellRadius,add_mul,one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (mul_pos m.dependency_pos hn).le (Real.sqrt_nonneg _))
  have hp : 0 ≤ m.padding φ i r j :=
    (mul_nonneg i.positive.le φ.radius_nonneg).trans (le_max_left _ _)
  filter_upwards [m.refresh_outside W φ i r j t n hj] with p he X γ f hf
  exact m.exterior i r B c d a hn j hn' hj t he
    (hh.trans (le_add_of_nonneg_right (by positivity))) X γ f
      (hf.mono fun _ h h₀ => h (by linarith only [h₀,hρ]))

end Method
end Critical.Shield
