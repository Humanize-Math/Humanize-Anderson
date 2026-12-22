import Critical.MaskGeometry

/-! Locality of the two variational tests and a single full insertion.
Equality of the input quadratic forms is required only on vectors supported
in the relevant physical ball. No spectral gap is used. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

def AgreeOn (A B : Hamiltonian) (y : UnitTorus) (R : ℝ) : Prop :=
  ∀ u : UnitTorusDomain, Screen.Supported u (testing R y) →
    Screen.form A u = Screen.form B u

namespace AgreeOn
variable {A B : Hamiltonian} {x y : UnitTorus} {R r : ℝ} (h : AgreeOn A B y R)
include h

theorem shrink (hr : dist x y + r ≤ R) : AgreeOn A B x r := by
  intro u hu
  apply h
  filter_upwards [hu] with z hz
  intro he
  apply hz
  intro ha
  have h₀ : dist z x ≤ r := ha
  apply he
  change dist z y ≤ R
  linarith only [dist_triangle z x y,h₀,hr]

theorem mono (hr : r ≤ R) : AgreeOn A B y r :=
  h.shrink (by simpa using hr)

theorem level (a : RealAxis.HeatSymbol) (t : ℝ) (u : UnitTorusDomain)
    (hu : Screen.Supported u (testing R y)) :
    Screen.level a (Screen.form A) t u = Screen.level a (Screen.form B) t u := by
  rw [Screen.level,Screen.level,h u hu]

theorem reading (a : RealAxis.HeatSymbol) (t : ℝ) (p : UnitTorusL2) :
    Local.reading a A t (testing R y) p = Local.reading a B t (testing R y) p := by
  have hv : Local.values a A t (testing R y) p = Local.values a B t (testing R y) p := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u,hu,by rw [Local.trial,Local.trial,h.level a t u hu]⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u,hu,by rw [Local.trial,Local.trial,h.level a t u hu]⟩
  rw [Local.reading,Local.reading,Local.value,Local.value,hv]

theorem rayleigh (a : RealAxis.HeatSymbol) (t : ℝ) :
    Screen.rayleigh a (Screen.form A) t (testing R y) =
      Screen.rayleigh a (Screen.form B) t (testing R y) := by
  unfold Screen.rayleigh
  congr 1
  ext z
  constructor
  · rintro ⟨u,hu,hp,rfl⟩
    exact ⟨u,hu,hp,by rw [h.level a t u hu]⟩
  · rintro ⟨u,hu,hp,rfl⟩
    exact ⟨u,hu,hp,by rw [h.level a t u hu]⟩

end AgreeOn

variable {Z : Type} [MeasurableSpace Z] {x : UnitTorus} {R : ℝ}

theorem Probes.run_local (p : Probes) (b : Sample Z) (a : RealAxis.HeatSymbol)
    (t : ℝ) {u v : Z} (h : AgreeOn (b.A u) (b.A v) x R) :
    p.run b a t R u x = p.run b a t R v x := by
  unfold run
  exact congrArg score (funext fun i => h.reading a t (p.p i x))

theorem Choice.mask_local (b : Choice Z) (d : Density) {w : ℝ} (hw : 0 < w)
    (η : Z → C(UnitTorus, ℝ)) {u v : Z}
    (hu : η u x = η v x) (h : ∀ y, dist x y ≤ w → b.F u y = b.F v y) :
    b.mask d hw η u x = b.mask d hw η v x := by
  have he : b.smooth d hw u x = b.smooth d hw v x := by
    apply integral_congr_ae
    filter_upwards with y
    rcases le_or_gt (dist x y) w with hy|hy
    · rw [h y hy]
    · rw [d.support hw x y hy,zero_mul,zero_mul]
  change ψ (b.smooth d hw u x + j₀ (η u x)) = ψ (b.smooth d hw v x + j₀ (η v x))
  rw [he,hu]

private theorem correction_local {t n : ℝ} {e : Screen.Change t}
    (ht : 0 < t) (h : Screen.Truncated e n) (p q : C(UnitTorus, ℝ))
    (he : ∀ z ∈ testing (R + Real.sqrt t) x, p z = q z)
    (u : UnitTorusDomain) (hu : Screen.Supported u (testing R x)) :
    ⟪(u:UnitTorusL2),Screen.correction e.M t e.Φ (Screen.multiplication p) u⟫_ℂ =
    ⟪(u:UnitTorusL2),Screen.correction e.M t e.Φ (Screen.multiplication q) u⟫_ℂ := by
  have hS : MeasurableSet (testing R x) := measurableSet_closedBall
  have hT : MeasurableSet (testing (R + Real.sqrt t) x) := measurableSet_closedBall
  have hr : ∀ z ∉ testing (R + Real.sqrt t) x, ∀ y ∈ testing R x,
      Real.sqrt t / 10 ≤ dist z y := by
    intro z hz y hy
    change ¬dist z x ≤ R + Real.sqrt t at hz
    change dist y x ≤ R at hy
    linarith only [dist_triangle z y x,hy,not_le.mp hz,Real.sqrt_pos.mpr ht]
  have hv := (h.spread hS hT hr).vanish (u:UnitTorusL2) hu
  rw [Screen.correction_inner,Screen.correction_inner,Screen.multiplication_inner,
    Screen.multiplication_inner]
  congr 2
  apply integral_congr_ae
  filter_upwards [hv] with z hz
  by_cases hm : z ∈ testing (R + Real.sqrt t) x
  · rw [he z hm]
  · simp [hz hm]

namespace Rule
variable {β τ N n : ℝ} {s : Setup β}
  (f : Rule Z) (r : Mesh s N τ) (hn : 0 < n) (d : Sample Z)

theorem update_local (j : ℕ) {u v : Z}
    (h : AgreeOn (((f.flow r hn d).layer d j).start.A u)
      (((f.flow r hn d).layer d j).start.A v) x R)
    (hp : ∀ z ∈ testing (R + Real.sqrt (r.t (j+1))) x,
      (f.paint r hn d).m j u z = (f.paint r hn d).m j v z) :
    AgreeOn (((f.flow r hn d).layer d (j+1)).start.A u)
      (((f.flow r hn d).layer d (j+1)).start.A v) x R := by
  let l := (f.flow r hn d).layer d j
  have ht : Screen.Truncated (l.full u) n :=
    ⟨rfl,_,l.measurable,l.range,((f.flow r hn d).dose j).inner,
      ((f.flow r hn d).dose j).outer,rfl⟩
  have hm : 24 ≤ l.M := s.amp
  have he (ω : Z) : (l.full ω).K = Screen.multiplication ((f.paint r hn d).m j ω) :=
    (f.paint r hn d).full r hn d j ω
  intro g hg
  rw [Flow.next,l.full_form _ hm,l.full_form _ hm,Screen.Change.add,Screen.Change.add,h g hg,
    Screen.Change.U,Screen.Change.U,he,he]
  exact congrArg (fun z : ℂ => Screen.form (l.start.A v) g + z.re)
    (correction_local l.time ht _ _ hp g hg)

end Rule
end Critical.Shield
