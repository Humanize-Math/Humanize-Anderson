import Critical.AlarmHalfState

/-! The accepted tests are transported only for completed arcs.
On the final arc the two endpoints may differ. The strict cap only
needs to be transported up to the evaluation time. -/
noncomputable section
namespace Critical.Shield.Method.Half
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Shield Shield.Method Shield.Alarm Topology
open scoped FixedMass NNReal ContinuousMap InnerProductSpace
local instance alarmHalfTransferInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β N M τ : ℝ} {q : Seed.Plan β} {m : Method q.setup}
  {r : Mesh q.setup N τ} {s : Mesh q.half.setup M τ}
  {i j : ℕ} {n : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {L B J A : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {ρ : Cutoff} {G : KineticMatrix} {hG : matrixCube G (1/8)} {c x : ℝ}
  {r₁ : Mesh q.setup N (micro L B ρ)} {s₁ : Mesh q.half.setup M (micro L B ρ)}
  {hn : 0 < (⌊ρ.length⌋₊:ℝ)}


private def exactTrust (m : Method q.setup) (P : ProbabilityMeasure Ω) (ρ : Cutoff)
    (x τ : ℝ) (a : RealAxis.HeatSymbol) (b : Sample (Space Ω)) {t : ℝ} (ht : 0 < t) :=
  let w := Real.sqrt t
  let tile := (cover (Real.sqrt_pos.mpr ht)).some
  ∀ u : Fin tile.n, (law P : Measure (Space Ω)).real
    {ω | ∃ y, dist y (tile.center u) ≤ 2*w ∧
      (m.H-2 ≤ (m.probes w).run b a t (m.C*⌊ρ.length⌋₊*w) ω y ∨
        Screen.rayleigh a (Screen.form (b.A ω)) t (testing (m.width.B*w) y) ≤ 7*(10*q.setup.δ))}
    ≤ deviation ρ x τ t

private theorem exactTrust_eq (m : Method q.setup) (P : ProbabilityMeasure Ω) (ρ : Cutoff)
    (x τ : ℝ) (a : RealAxis.HeatSymbol) {b b' : Sample (Space Ω)} {t t' : ℝ}
    (ht : 0 < t) (ht' : 0 < t') (he : b = b') (he' : t = t') :
    exactTrust m P ρ x τ a b ht = exactTrust m P ρ x τ a b' ht' := by
  subst b' t'
  rfl

variable (m W φ hG hn r₁ s₁ c x)
local notation "leftCourse" => physical W φ m L B N ρ c x hG hn r₁
local notation "rightCourse" => physical W φ m.half L B M ρ c x hG hn s₁

theorem field (hM : M ≤ 2*N) (hj : j < r₁.k) (t : ℝ) :
    courseField leftCourse j t = courseField rightCourse j t := by
  unfold courseField
  rw [pre (W := W) (m := m) (s₁ := s₁) hM hj]
  rfl

theorem height (hM : M ≤ 2*N) (hj : j < r₁.k) (t : ℝ) :
    heightAt leftCourse P j t = heightAt rightCourse P j t := by
  unfold heightAt
  rw [field (s₁ := s₁) (m := m) (W := W) (φ := φ) (hG := hG) (hn := hn) (r₁ := r₁)
    (x := x) (c := c) hM hj t]

variable {m W φ hG hn r₁ s₁ c x}

theorem trusted (hM : M ≤ 2*N) (hj : j+1 < r₁.k)
    (ht : (leftCourse).trusted (law P : Measure (Space Ω)) j) :
    (rightCourse).trusted (law P : Measure (Space Ω)) j := by
  have he := pre (m := m) (W := W) (φ := φ) (hG := hG) (hn := hn) (r₁ := r₁) (s₁ := s₁)
    (c := c) (x := x) hM (Nat.lt_of_succ_lt hj)
  exact (exactTrust_eq m P ρ x (micro L B ρ) (matrixHeat G hG)
    (r₁.pos (j+1)) (s₁.pos (j+1)) he (common r₁ s₁ hM hj).2).mp ht

theorem transfer (hM : M ≤ 2*N) (hj : j < r₁.k) {t : ℝ} (ht : t ∈ r₁.arc j)
    (hbc : BeforeCap P A leftCourse) (hp : priorSafe leftCourse P j)
    {A' : ℝ} (hA : A ≤ A') :
    nearCap rightCourse P (A'*ρ.variance) (coupling ρ.strength ρ.ε) j t ∧
    priorSafe rightCourse P j := by
  have hh : ∀ i ≤ j, ∀ y ∈ r₁.arc i, |heightAt rightCourse P i y| < A'*ρ.variance := by
    intro i hi y hy
    rw [← height (s₁ := s₁) (m := m) (W := W) (φ := φ) (hG := hG) (hn := hn) (r₁ := r₁)
      (x := x) (c := c) hM (hi.trans_lt hj) y]
    exact (hbc.prefix hj hp i (Nat.lt_succ_of_le hi) y hy).trans_le
      (mul_le_mul_of_nonneg_right hA ρ.variance_pos.le)
  refine ⟨⟨?_,?_,(hh _ le_rfl _ ht).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩,?_⟩
  · intro i hi y hy
    apply hh i hi.le y
    rw [previous r₁ s₁ hM (show i+1 < r₁.k from Nat.lt_of_le_of_lt hi hj)]
    exact hy
  · intro y hy he
    apply hh j le_rfl y
    exact ⟨(left r₁ s₁ hM hj).le.trans hy.1,he.le.trans ht.2⟩
  · intro i hi
    exact trusted hM (Nat.lt_of_le_of_lt hi hj) (hp i hi)

theorem costs (hM : M ≤ 2*N) (hj : j < r₁.k) {t K : ℝ}
    (h : LowOrders rightCourse P j t (coupling ρ.strength ρ.ε) rates ∧
      PeelPoints rightCourse P j t e.f e.z K e.c) :
    LowOrders leftCourse P j t (coupling ρ.strength ρ.ε) rates ∧
      PeelPoints leftCourse P j t e.f e.z K e.c := by
  have he := field (s₁ := s₁) (m := m) (W := W) (φ := φ) (hG := hG) (hn := hn) (r₁ := r₁)
    (x := x) (c := c) hM hj t
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [he]; exact h.1.first
  · rw [he]; exact h.1.pair
  · unfold PeelPoints
    rw [he]
    exact h.2

end Critical.Shield.Method.Half

