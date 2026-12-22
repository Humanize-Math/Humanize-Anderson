import Critical.TransitInset
import Critical.AlarmTiltCompare

/-! The guard on the prefix identifies the physical endpoint even
when the clipping thresholds of the two experiments differ. -/
noncomputable section
namespace Critical.Shield.Method.Tilt
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Shield Shield.Method Shield.Alarm Topology
open scoped FixedMass NNReal ContinuousMap InnerProductSpace
local instance transitReleaseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open MeanPath
variable {R : ℝ} {a : Course (Space Ω) m}


variable {T H : ℝ} {b : Course (Space Ω) m}

theorem face_value (h : BeforeCap P T a) (hp : priorSafe a P a.r.k) (ha : T ≤ A) :
    reading a P R A = Cap.clip R (terminalValue a P) := by
  have he : Stop a P (A*a.i.variance) a.r.k (a.r.logPoint a.r.k) := by
    refine ⟨le_rfl,a.r.arc_left _,?_,?_,fun h => (lt_irrefl _ h).elim⟩
    · intro i hi x hx
      exact (h i hi (fun l hl => hp l (hl.trans hi)) x hx).trans_le
        (mul_le_mul_of_nonneg_right ha a.i.variance_pos.le)
    intro x hx hh
    rw [a.r.last_arc,Set.mem_singleton_iff] at hx
    exact (not_lt.mpr hx.ge hh).elim
  exact he.reading_eq

theorem release (hr : 0 < R) (hT : 5*R < T) (ha : T ≤ A)
    (hu : |c| ≤ 17/20*R) (hc : Interior a P R c)
    (hb : BeforeCap P T b) (hp : priorSafe b P b.r.k)
    (h : |reading b P T (4*T) - reading a P T (4*T)| ≤ 3/20*R) :
    |reading b P R A| ≤ R := by
  have ht : 0 < T := by linarith only [hr,hT]
  have h₀ : BeforeCap P (5*R) a := fun i hi _ => hc.bound i hi.le
  rw [face_value hb hp (by linarith only [ht]),
    face_value h₀ hc.trusted (by linarith only [hT,ht]),← hc.actual] at h
  have h₁ : ∀ {y B : ℝ}, |y| ≤ B → Cap.clip B y = y := by
    intro y B hy
    have hh := (abs_nonneg y).trans hy
    rw [Cap.clip,min_eq_right (by linarith only [hh,(abs_le.mp hy).2]),
      max_eq_right (by linarith only [hh,(abs_le.mp hy).1])]
  rw [h₁ (by linarith only [hT,hu,hr] : |c| ≤ T)] at h
  have hz : |Cap.clip T (terminalValue b P)| ≤ R := by
    linarith only [h,hu,abs_sub_abs_le_abs_sub (Cap.clip T (terminalValue b P)) c]
  rw [clip_small ht (hz.trans (by linarith only [hr,hT]))] at hz
  rwa [face_value hb hp ha,h₁ hz]

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem Data.release_at (y : Data W φ m L B J T rates e H) (hr : 0 < R) (hT : 5*R < T)
    (ha : T ≤ A) :
    ∀ᶠ M in atTop, ∀ {N : ℝ} (p : Record.Point M L) (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i),
    Fits q.setup N ⌊p.i.length⌋₊ m.width.B → Principal p.kinetic →
    |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ 2*(β/2)/1000 →
    matrixCube p.G (1/Real.sqrt p.i.length) →
    |p.c-1| < J*p.g^2/p.i.ε^2 → ∀ u, |u| ≤ 17/20*R → Interior (course W φ m p r h p.c) P R u →
    ∀ d : ℝ, |d| ≤ L*Real.exp (2*M) → |p.c-d| ≤ Real.sqrt (β/2) →
    |d-1| < J*p.g^2/p.i.ε^2 → |reading (course W φ m p r h d) P R A| ≤ R := by
  obtain ⟨D,hD⟩ := y.bounds.trust
  have he := (tendsto_inv_atTop_zero (𝕜 := ℝ) |>.pow 2).const_mul (3:ℝ)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at he
  filter_upwards [y.compare (by linarith only [hr,hT]) hT,eventually_ge_atTop D,
    he.eventually (ge_mem_nhds (show 0 < 3/20*R by positivity))] with M hm hd he'
  intro N p r h ht hp h₁ h₂ hc u hu hi d hv hw hx
  have hb : BeforeCap P (5*R) (course W φ m p r h p.c) := fun j hj _ => hi.bound j hj.le
  obtain ⟨hb',_,hf⟩ := hm p r h ht hp h₁ h₂ hc hb d hv hw hx
  let z := Vary.atMass p d hv
  have hu' : Half.Domain W φ m L B J T (course W φ m p r h d) :=
    ⟨hb',M,N,z,r,h,ht,hp,hx,h₁,h₂,rfl⟩
  exact release hr hT ha hu hi hb' (hD _ hu' (hd.trans p.size.length.ge)) (hf.trans he')

end Critical.Shield.Method.Tilt
