import Critical.AlarmTiltCompare

/-! Any intermediate mass sufficiently near a dyadic record controls
that record. The microscopic mass bound is recovered at the initial
height, with no identification of masses from equality of courses. -/
noncomputable section
namespace Critical.Shield.Method.Tilt
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Shield Shield.Method Shield.Alarm Topology
open scoped FixedMass NNReal ContinuousMap InnerProductSpace
local instance alarmTiltRecoverInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



theorem mass_at_zero (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
    (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
    (hd : β ≤ 10*q.δ) (hu : 2*(φ.radius+3) < Real.exp p.i.length)
    (hJ : massLimit (L+1) B A φ.exists_initialNoiseTest_scale.choose < J)
    (hh : BeforeCap P A (course W φ m p r h p.c)) :
    |p.c-1| < J*p.g^2/p.i.ε^2 := by
  let ξ := p.i.y*Real.sqrt p.G.det/p.i.length - 1
  have hi : |m.track W φ q p r h 0 (r.logPoint 0)| ≤ A*p.g^2 := by
    rw [m.track_supply W φ q p r h ht hp hd ξ (Nat.zero_le _) (r.arc_left 0)]
    exact (hh 0 (grid_pos h r) (fun _ hl => (Nat.not_lt_zero _ hl).elim) _ (r.arc_left 0)).le
  rw [show Real.exp p.i.length = 1/p.i.ε from Real.exp_log (one_div_pos.mpr p.i.positive),
    lt_div_iff₀ p.i.positive,mul_comm] at hu
  have hD := φ.exists_initialNoiseTest_scale.choose_spec.2 _ p.i.positive hu
  exact (m.recover_mass W φ q p r h ht hp hd hD hi).trans_lt
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hJ (sq_pos_of_pos p.g_positive))
      (sq_pos_of_pos p.i.positive))


open MeanPath
variable {H R : ℝ} [StandardBorelSpace Ω] [Nonempty Ω]

theorem Data.near_mass (y : Data W φ m L B J A rates e H) (hR : R < A)
    (hJ : massLimit (L+1) B A φ.exists_initialNoiseTest_scale.choose < J) :
    ∀ᶠ N in atTop, ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i),
    Fits q.setup N ⌊p.i.length⌋₊ m.width.B → Principal p.kinetic →
    ∀ c : ℝ, |c| ≤ L*Real.exp (2*N) → |c-p.c| ≤ Real.sqrt (β/2) →
    Half.Domain W φ m L B J R (course W φ m p r h c) →
    |p.c-1| < J*p.g^2/p.i.ε^2 ∧ BeforeCap P A (course W φ m p r h p.c) := by
  filter_upwards [y.prefix,y.last,tiny q.beta hR,Real.tendsto_exp_atTop.eventually
    (eventually_gt_atTop (2*(φ.radius+3)))] with M hpre hlast he hu
  intro p r h ht hp c hm hc hh
  let a := course W φ m p r h c
  let b := course W φ m p r h p.c
  let p' := Vary.atMass p c hm
  have ha : BeforeCap P A a := fun j hj hs u hu =>
    (hh.1 j hj hs u hu).trans_le (mul_le_mul_of_nonneg_right hR.le p.i.variance_pos.le)
  have hor : Half.Domain W φ m L B J A a := ⟨ha,hh.2⟩
  have hl := p.size.length
  have hs : (M⁻¹)^3 ≤ (M⁻¹)^2*p.i.variance := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (inv_le_pair p.size) (sq_nonneg _)
  obtain ⟨hua,_⟩ := hlast hl hor
  have h₀ (j) (hj : j < r.k) (u) (hu : u ∈ r.arc j) : |heightAt a P j u| ≤ R*p.i.variance :=
    (hh.1 j hj (fun i hi => hua i (hi.trans hj)) u hu).le
  have h₁ (j) (hj : j < r.k) (u) (hu : u ∈ r.arc j) :
      |heightAt b P j u - heightAt a P j u| ≤ (M⁻¹)^3 :=
    (hpre p' r h ht hp hor p.c p.mass hc j hj u hu).trans he.1
  have hb : BeforeCap P A b := by
    intro j hj _ u hu
    have hu' := abs_sub_abs_le_abs_sub (heightAt b P j u) (heightAt a P j u)
    have h₃ : R + (M⁻¹)^2 < A := by
      have hM := p.i.length_pos.trans_eq hl
      linarith only [he.2,show 0 < (M⁻¹)^2 by positivity]
    change |heightAt b P j u| < A*p.i.variance
    linarith only [h₁ j hj u hu,h₀ j hj u hu,hu',hs,
      mul_lt_mul_of_pos_right h₃ p.i.variance_pos]
  rw [← hl] at hu
  exact ⟨mass_at_zero p r h ht hp y.close hu hJ hb,hb⟩

end Critical.Shield.Method.Tilt
