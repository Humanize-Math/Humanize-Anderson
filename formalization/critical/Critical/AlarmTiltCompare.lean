import Critical.AlarmTiltRead

/-! Uniform continuity in the mass along the physical shooting interval.
The direction of the implication matters: the stopping hypothesis is
imposed at a single mass. The nearby course earns its own trust and
reaches its own terminal face. -/
noncomputable section
namespace Critical.Shield.Method.Tilt
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Shield Shield.Method Shield.Alarm Topology
open scoped FixedMass NNReal ContinuousMap InnerProductSpace
local instance alarmTiltCompareInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {H R : ℝ} [StandardBorelSpace Ω] [Nonempty Ω]

theorem Data.compare (y : Data W φ m L B J A rates e H) (hA : 0 < A) (hR : R < A) :
    ∀ᶠ M in atTop, ∀ {N : ℝ} (p : Record.Point M L) (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i),
    Fits q.setup N ⌊p.i.length⌋₊ m.width.B → Principal p.kinetic →
    |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ 2*(β/2)/1000 →
    matrixCube p.G (1/Real.sqrt p.i.length) →
    |p.c-1| < J*p.g^2/p.i.ε^2 → BeforeCap P R (course W φ m p r h p.c) →
    ∀ d : ℝ, |d| ≤ L*Real.exp (2*M) → |p.c-d| ≤ Real.sqrt (β/2) →
    |d-1| < J*p.g^2/p.i.ε^2 →
    let a := course W φ m p r h p.c
    let b := course W φ m p r h d
    BeforeCap P A b ∧ Half.Small P A b ∧
      |reading b P A (4*A) - reading a P A (4*A)| ≤ 3*(M⁻¹)^2 := by
  filter_upwards [y.prefix,y.last,tiny q.beta hR] with M hpre hlast he
  intro N p r h ht hp hx hG hmass hh d hm hc hd a b
  have ha : BeforeCap P A a := fun j hj hs u hu =>
    (hh j hj hs u hu).trans_le (mul_le_mul_of_nonneg_right hR.le p.i.variance_pos.le)
  have hor : Half.Domain W φ m L B J A a := ⟨ha,M,N,p,r,h,ht,hp,hmass,hx,hG,rfl⟩
  have hl := p.size.length
  have hs : (M⁻¹)^3 ≤ (M⁻¹)^2*p.i.variance := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (inv_le_pair p.size) (sq_nonneg _)
  obtain ⟨hua,hua'⟩ := hlast hl hor
  have h₀ (j) (hj : j < r.k) (u) (hu : u ∈ r.arc j) : |heightAt a P j u| ≤ R*p.i.variance :=
    (hh j hj (fun i hi => hua i (hi.trans hj)) u hu).le
  have h₁ (j) (hj : j < r.k) (u) (hu : u ∈ r.arc j) :
      |heightAt b P j u - heightAt a P j u| ≤ (M⁻¹)^3 :=
    (hpre p r h ht hp hor d hm hc j hj u hu).trans he.1
  have hb : BeforeCap P A b := by
    intro j hj _ u hu
    have hu' := abs_sub_abs_le_abs_sub (heightAt b P j u) (heightAt a P j u)
    have h₃ : R + (M⁻¹)^2 < A := by
      have hM := p.i.length_pos.trans_eq hl
      linarith only [he.2,show 0 < (M⁻¹)^2 by positivity]
    change |heightAt b P j u| < A*p.i.variance
    linarith only [h₁ j hj u hu,h₀ j hj u hu,hu',hs,
      mul_lt_mul_of_pos_right h₃ p.i.variance_pos]
  let p' := Vary.atMass p d hm
  have hor' : Half.Domain W φ m L B J A b := ⟨hb,M,N,p',r,h,ht,hp,hd,hx,hG,rfl⟩
  obtain ⟨hub,hub'⟩ := hlast hl hor'
  have hj : r.k-1 < r.k := Nat.sub_lt (grid_pos h r) (by decide)
  have hja : |heightAt a P r.k (r.logPoint r.k) -
      heightAt a P (r.k-1) (r.logPoint (r.k-1+1))| ≤ (M⁻¹)^3 := by
    have ha' : |heightAt a P (r.k-1+1) (r.logPoint (r.k-1+1)) -
        heightAt a P (r.k-1) (r.logPoint (r.k-1+1))| ≤ (M⁻¹)^3 := hua' (r.k-1) hj
    simpa only [Nat.sub_add_cancel (grid_pos h r)] using ha'
  have hjb : |heightAt b P r.k (r.logPoint r.k) -
      heightAt b P (r.k-1) (r.logPoint (r.k-1+1))| ≤ (M⁻¹)^3 := by
    have hb' : |heightAt b P (r.k-1+1) (r.logPoint (r.k-1+1)) -
        heightAt b P (r.k-1) (r.logPoint (r.k-1+1))| ≤ (M⁻¹)^3 := hub' (r.k-1) hj
    simpa only [Nat.sub_add_cancel (grid_pos h r)] using hb'
  exact ⟨hb,last_compare (a := a) (b := b) hA rfl hs he.2 ha hb hua hub hja hjb
    (h₀ _ hj _ (r.arc_right _)) (h₁ _ hj _ (r.arc_right _))⟩

end Critical.Shield.Method.Tilt

