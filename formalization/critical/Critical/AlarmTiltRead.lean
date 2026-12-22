import Critical.AlarmTiltPrefix

/-! Terminating the comparison at the last insertion. Every earlier
face uses the exponential estimate and the two final jumps are charged
separately. The estimates also apply when the last interval has length zero. -/
noncomputable section
namespace Critical.Shield.Method.Tilt
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Shield Shield.Method Shield.Alarm Topology
open scoped FixedMass NNReal ContinuousMap InnerProductSpace
local instance alarmTiltReadInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β N M τ : ℝ} {q : Seed.Plan β} {m : Method q.setup}
  {r : Mesh q.setup N τ}
  {i j : ℕ} {n : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {L B J A : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {ρ : Cutoff} {G : KineticMatrix} {hG : matrixCube G (1/8)} {c x : ℝ}
  {r₁ : Mesh q.setup N (micro L B ρ)}
  {hn : 0 < (⌊ρ.length⌋₊:ℝ)}


open MeanPath

theorem grid_pos (h : Start φ (Seed.copy W 0) q.setup L B N ρ)
    (r : Mesh q.setup N (micro L B ρ)) : 0 < r.k := by
  have hh : 1 ≤ 8*(L+B+1) := by linarith only [h.hl,h.hb]
  have hn := (show 0 ≤ N by linarith only [h.bottom,hh])
  have he : β*N ≤ ρ.length := (mul_le_of_le_one_left hn q.short).trans h.low
  have hx : r.t 0 < r.t r.k := by
    rw [r.start,r.stop,micro]
    exact (div_le_self (Real.exp_pos _).le hh).trans_lt (Real.exp_lt_exp.mpr
      (by linarith only [he,Nat.lt_floor_add_one ρ.length]))
  exact Nat.pos_of_ne_zero (fun he => (lt_irrefl _ (he ▸ hx : r.t 0 < r.t 0)))

theorem tiny (hβ : 0 < β) {R : ℝ} (hR : R < A) :
    ∀ᶠ M : ℝ in atTop, Real.exp (-(β/4)*M) ≤ (M⁻¹)^3 ∧ R+2*(M⁻¹)^2 ≤ A := by
  have he := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(3:ℕ)) (β/4) (by positivity)
  have he' : Tendsto (fun M : ℝ => M^3*Real.exp (-(β/4)*M)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast,neg_mul] using he
  have hx : Tendsto (fun M : ℝ => R+2*(M⁻¹)^2) atTop (𝓝 R) := by
    simpa using ((tendsto_inv_atTop_zero.pow 2).const_mul (2:ℝ)).const_add R
  filter_upwards [eventually_gt_atTop (0:ℝ),he'.eventually (ge_mem_nhds zero_lt_one),
    hx.eventually (ge_mem_nhds hR)] with M hM hu hv
  refine ⟨?_,hv⟩
  rw [inv_pow,← one_div,le_div_iff₀' (by positivity)]
  exact hu

private theorem close_last {a : Course (Space Ω) m}
    (hA : 0 < A) (hh : BeforeCap P A a) (hp : priorSafe a P a.r.k)
    (hc : |heightAt a P a.r.k (a.r.logPoint a.r.k)| ≤ A*a.i.variance) :
    reading a P A (4*A) = terminalValue a P ∧ Half.Small P A a := by
  have hv := a.i.variance_pos
  have ht := mul_lt_mul_of_pos_right (show A < 4*A by linarith only [hA]) hv
  have hs : Stop a P (4*A*a.i.variance) a.r.k (a.r.logPoint a.r.k) := by
    refine ⟨le_rfl,a.r.arc_left _,?_,?_,fun h => (lt_irrefl _ h).elim⟩
    · intro j hj t he
      exact (hh j hj (fun i hi => hp _ (hi.trans hj)) t he).trans ht
    · intro t he hl
      rw [a.r.last_arc,Set.mem_singleton_iff] at he
      exact (not_lt.mpr he.ge hl).elim
  have hc' : |terminalValue a P| ≤ A := by
    rw [terminalValue,abs_div,abs_of_pos hv,div_le_iff₀ hv]
    exact hc
  suffices hh : reading a P A (4*A) = terminalValue a P from
    ⟨hh,by rw [Half.Small,hh]; exact hc'⟩
  rw [hs.reading_eq]
  change Cap.clip A (terminalValue a P) = _
  rw [Cap.clip,min_eq_right (by linarith only [(abs_le.mp hc').2,hA]),
    max_eq_right (by linarith only [(abs_le.mp hc').1,hA])]

variable {H : ℝ} {a : Course (Space Ω) m}

theorem Data.last (y : Data W φ m L B J A rates e H) :
    ∀ᶠ M : ℝ in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = M →
    Half.Domain W φ m L B J A a → priorSafe a P a.r.k ∧
      ∀ j < a.r.k, let X := a.r.logPoint (j+1)
      |heightAt a P (j+1) X - heightAt a P j X| ≤ (M⁻¹)^3 := by
  obtain ⟨T,ht⟩ := y.bounds.trust
  obtain ⟨g⟩ := y.bounds.family
  filter_upwards [eventually_ge_atTop T,post_scalar W φ m (L+1) B g.profiles] with M hn hu
  intro a ha he
  have hp := ht _ he (hn.trans_eq ha.symm)
  exact ⟨hp,fun j hj => hu a ha (y.bounds.origin _ he) j hj (fun l hl => hp l (hl.trans_le hj))⟩

theorem last_compare {a b : Course (Space Ω) m} {R u X : ℝ} {j : ℕ}
    (hA : 0 < A) (hx : a.i.variance = b.i.variance)
    (he : u ≤ (M⁻¹)^2*a.i.variance) (hr : R + 2*(M⁻¹)^2 ≤ A)
    (ha : BeforeCap P A a) (hb : BeforeCap P A b)
    (hpa : priorSafe a P a.r.k) (hpb : priorSafe b P b.r.k)
    (h₁ : |heightAt a P a.r.k (a.r.logPoint a.r.k) - heightAt a P j X| ≤ u)
    (h₂ : |heightAt b P b.r.k (b.r.logPoint b.r.k) - heightAt b P j X| ≤ u)
    (h₀ : |heightAt a P j X| ≤ R*a.i.variance)
    (h₃ : |heightAt b P j X - heightAt a P j X| ≤ u) :
    Half.Small P A b ∧ |reading b P A (4*A) - reading a P A (4*A)| ≤ 3*(M⁻¹)^2 := by
  have hv := a.i.variance_pos
  have hh := mul_le_mul_of_nonneg_right hr hv.le
  have h₄ := (abs_sub_le _ (heightAt b P j X) _).trans (add_le_add h₂ h₃)
  have h₅ : |heightAt a P a.r.k (a.r.logPoint a.r.k)| ≤ A*a.i.variance := by
    linarith only [h₁,h₀,hh,he,(abs_nonneg _).trans h₁,
      abs_sub_abs_le_abs_sub (heightAt a P a.r.k (a.r.logPoint a.r.k)) (heightAt a P j X)]
  have h₆ : |heightAt b P b.r.k (b.r.logPoint b.r.k)| ≤ A*b.i.variance := by
    rw [← hx]
    linarith only [h₄,h₀,hh,he,
      abs_sub_abs_le_abs_sub (heightAt b P b.r.k (b.r.logPoint b.r.k)) (heightAt a P j X)]
  obtain ⟨hu,hs⟩ := close_last hA hb hpb h₆
  refine ⟨hs,?_⟩
  rw [hu,(close_last hA ha hpa h₅).1,terminalValue,terminalValue,← hx,← sub_div,abs_div,
    abs_of_pos hv,div_le_iff₀ hv]
  rw [abs_sub_comm] at h₁
  exact ((abs_sub_le _ (heightAt a P j X) _).trans (add_le_add h₄ h₁)).trans
    (by linarith only [he])

end Critical.Shield.Method.Tilt

