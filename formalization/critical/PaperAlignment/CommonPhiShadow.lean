import Critical.ScoreFinite

noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance commonPhiShadowFact1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance commonPhiShadowFact2 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance commonPhiShadowFact3 : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 720000
namespace Shadow

/-! Change coordinates in a single screened form. The Hamiltonian shift
preserves the *whole* screened form and hence the selected probe readings.
Earlier layers retain their original anisotropic symbol. -/

variable {δ : ℝ} {a : Window}

theorem cube : matrixCube (1 : KineticMatrix) (1/8) := by
  intro i j
  rw [sub_self,abs_zero]
  norm_num

def symbol := matrixHeat 1 cube

def window (b : Window) : Window :=
  { b with
    a := symbol
    A := b.A + ((Screen.corr b.a b.t - Screen.corr symbol b.t).toLinearMap.comp
      UnitTorusDomain.subtype) }

theorem level (b : Window) (u : UnitTorusDomain) :
    Screen.level (window b).a (Screen.form (window b).A) b.t u =
      Screen.level b.a (Screen.form b.A) b.t u := by
  change (⟪b.A u + (Screen.corr b.a b.t u - Screen.corr symbol b.t u),(u:UnitTorusL2)⟫_ℂ).re +
    (⟪Screen.corr symbol b.t u,(u:UnitTorusL2)⟫_ℂ).re = _
  rw [inner_add_left,inner_sub_left,Complex.add_re,Complex.sub_re,Screen.level,Screen.form]
  ring

theorem lower (h : Screen.Lower a.a (Screen.form a.A) a.t δ) :
    Screen.Lower (window a).a (Screen.form (window a).A) a.t δ := by
  intro u
  rw [level]
  exact h u

theorem reading (b : Window) (S : Set UnitTorus) (f : UnitTorusL2) :
    Local.reading (window b).a (window b).A b.t S f = Local.reading b.a b.A b.t S f := by
  have he : Local.values (window b).a (window b).A b.t S f = Local.values b.a b.A b.t S f := by
    ext x
    simp only [Local.values,Set.mem_setOf_eq,Local.trial,level]
  rw [Local.reading,Local.reading,Local.value,Local.value,he]

theorem score_eq (b : Window) (y : UnitTorus) :
    scoreAt (window b) y = scoreAt b y := by
  unfold scoreAt
  exact congrArg score (funext fun i => reading b _ (b.probes.p i y))

def ray (p : Ray a δ) : Ray (window a) δ :=
  ⟨p.y,p.near,p.low.u,p.low.support,p.low.unit, by
    change a.t * Screen.level (window a).a (Screen.form (window a).A) a.t p.low.u ≤ _
    rw [level]
    exact p.low.energy⟩

variable {b : ℕ → Window} {e : EuclideanRealL2}
  {p : ∀ n, Ray (b n) (4/3*δ)}

abbrev Lift (p : ∀ n, Ray (b n) (4/3*δ)) (e : EuclideanRealL2) :=
  Rays (b := fun n => window (b n)) (fun n => ray (p n)) e

theorem extract (hp : Tendsto (fun n => (b n).L) atTop atTop)
    {B : ℝ} (hw : ∀ n, (b n).width ≤ B*Real.sqrt (b n).t)
    (hr : ∀ n, unitTorusL2Conjugation (p n).low.u = (p n).low.u) :
    ∃ (ρ : ℕ → ℕ) (e : EuclideanRealL2), StrictMono ρ ∧
      Lift (b := b ∘ ρ) (fun n => p (ρ n)) e :=
  extract_rays (p := fun n => ray (p n)) hp hw (fun _ => cube) tendsto_const_nhds
    (fun _ => rfl) hr

end Shadow
end Critical.Shield.Alarm.Selection
