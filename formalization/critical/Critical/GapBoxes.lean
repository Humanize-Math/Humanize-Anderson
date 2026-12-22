import Critical.GapEvolution
import Critical.GapSupport

/-! Local form data for the gap induction. The global IMS error and
the masked energy loss are derived from a kernel on the full torus
and the Rayleigh test throughout an enlarged box. -/
noncomputable section
namespace Critical.Screen
open FixedMass PAM4D MeasureTheory
open scoped FixedMass InnerProductSpace ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

def Supported (v : UnitTorusDomain) (S : Set UnitTorus) : Prop :=
  ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ S → (v:UnitTorusL2) x = 0

def rayleigh (a : RealAxis.HeatSymbol) (F : Form) (t : ℝ) (S : Set UnitTorus) :=
  sInf {y : ℝ | ∃ v, Supported v S ∧ 0 < mass v ∧ y = t * level a F t v / mass v}

theorem rayleigh_low {a : RealAxis.HeatSymbol} {F : Form} {t δ : ℝ}
    (ht : 0 < t) (hd : 0 < δ) (hg : Lower a F t δ)
    {u : UnitTorusDomain} {S : Set UnitTorus} (hu : Supported u S)
    (hl : level a F t u < 5*δ/t * mass u) : rayleigh a F t S < 5*δ := by
  have hm : 0 < mass u := (mass_nn u).lt_of_ne (by
    intro he
    have hh := hg u
    rw [← he,mul_zero] at hl hh
    exact not_lt.mpr hh hl)
  refine lt_of_le_of_lt (csInf_le ?_ ⟨u,hu,hm,rfl⟩) ?_
  · refine ⟨0,?_⟩
    rintro y ⟨v,_,hv,rfl⟩
    have h : 0 ≤ level a F t v := le_trans (by positivity) (hg v)
    exact div_nonneg (mul_nonneg ht.le h) hv.le
  · rw [div_lt_iff₀ hm,mul_comm t]
    rw [div_mul_eq_mul_div,lt_div_iff₀ ht] at hl
    exact hl

structure Boxes {t : ℝ} (b : Change t) (a : RealAxis.HeatSymbol) (F : Form) (δ : ℝ) where
  n : ℕ
  θ : Fin n → UnitTorus → ℝ
  slope : ℝ
  moment : ℝ
  gradient : ℝ
  small : gradient + slope*moment/2 ≤ δ/t
  kernel : KernelIMS θ slope moment
  loc : Form
  decompose : ∀ u, level a (b.add F) t u =
    loc u + (⟪(u:UnitTorusL2),kernel.operator u⟫_ℂ).re
  localize : Fin n → UnitTorusDomain → UnitTorusDomain
  localized : ∀ f j, ∀ᵐ x ∂(volume : Measure UnitTorus),
    (localize j f : UnitTorusL2) x = (θ j x:ℂ)*(f:UnitTorusL2) x
  kinetic : ∀ f, (∑ j, loc (localize j f)) - loc f ≤ gradient * mass f
  m : C(UnitTorus, ℝ)
  bounded : ∀ x, m x ∈ Set.Icc (0:ℝ) 1
  mask : b.K = multiplication m
  enlarged : Fin n → Set UnitTorus
  core : Fin n → Set UnitTorus
  centers : Fin n → Set UnitTorus
  testing : UnitTorus → Set UnitTorus
  on_core : ∀ j x, x ∉ core j → θ j x = 0
  core_meas : ∀ j, MeasurableSet (core j)
  enlarged_meas : ∀ j, MeasurableSet (enlarged j)
  separation : ∀ j, ∀ x ∉ enlarged j, ∀ y ∈ core j, Real.sqrt t/10 ≤ dist x y
  inside : ∀ j, ∀ y ∈ centers j, core j ⊆ testing y
  trigger : Activation m
  radius : ∀ j, ∀ x ∈ enlarged j, ∀ y ∉ centers j, trigger.ρ (x,y) = 0
  second : UnitTorus → ℝ
  v : ℝ → ℝ
  cutoff : ∀ q < 5*δ, v q = 1
  formula : ∀ y, trigger.F y =
    second y + (1-second y)*v (rayleigh a F t (testing y))

variable {a : RealAxis.HeatSymbol} {F : Form} {t δ : ℝ} {b : Change t}

theorem Boxes.split (h : Boxes b a F δ) (ht : 0 < t) (hd : 0 < δ) (hg : Lower a F t δ)
    (spread : ∀ j, Spread b.Φ (h.core j) (h.enlarged j)) : b.Localized a F δ := by
  intro f
  let u := fun j => h.localize j f
  have hm := h.kernel.mass_eq f (fun j => (u j:UnitTorusL2)) (h.localized f)
  refine ⟨h.n,u,hm,?_,?_⟩
  · have hi := h.kernel.bound f (fun j => (u j:UnitTorusL2)) (h.localized f)
    have hl : (∑ j, h.loc (u j)) - h.loc f ≤ h.gradient * mass f := h.kinetic f
    have hc := mul_le_mul_of_nonneg_right h.small (mass_nn f)
    simp_rw [h.decompose]
    rw [Finset.sum_add_distrib]
    unfold mass at hc hl ⊢
    linarith only [hi,hl,hc]
  · intro j hj
    have hs : Supported (u j) (h.core j) := by
      filter_upwards [h.localized f j] with x hx
      intro hx'
      rw [show (u j:UnitTorusL2) x = _ from hx,h.on_core j x hx',Complex.ofReal_zero,zero_mul]
    have hl (y : UnitTorus) (hy : y ∈ h.centers j) :
        rayleigh a F t (h.testing y) < 5*δ := by
      refine rayleigh_low ht hd hg ?_ hj
      exact hs.mono fun x hx hx' => hx (fun hx'' => hx' (h.inside j y hy hx''))
    have ha := h.trigger.rayleigh h.second (fun y => rayleigh a F t (h.testing y)) h.v
      (h.radius j) h.formula h.cutoff hl
    rw [h.mask,(spread j).no_loss _ hs h.m h.bounded ha]
    exact mul_nonneg (by positivity) (mass_nn _)

end Critical.Screen
