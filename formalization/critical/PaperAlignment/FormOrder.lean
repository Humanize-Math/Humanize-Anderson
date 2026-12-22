import PaperAlignment.FormInverse

/-! Quadratic order for an actual screened solution of the distributional
equation. No boundedness of the sum of the added potentials is needed. -/
noncomputable section
namespace Critical.Form
open FixedMass PAM4D MeasureTheory
open scoped InnerProductSpace Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 2400

variable {s κ : ℝ} {h : H} {hs : 0 < s}

/-- The source functional on the weak gradient graph. -/
def source (f : H) : V →ₗ[ℝ] ℝ where
  toFun z := ⟪f,value z⟫_ℝ
  map_add' x y := by rw [map_add,inner_add_right]
  map_smul' c x := by rw [map_smul,real_inner_smul_right]; rfl

/-- The order on the quadratic forms, with the same positive correction
as in the distributional equation. -/
theorem order_of_profile (hk : 0 < κ) (hk' : κ ≤ 1) (hh : ‖h‖ ≤ (1-κ)*Real.sqrt sobolevSq)
    {U K : H →L[ℝ] V} (hU : Solves (h := h) hs U) (hK : Solves (h := 0) hs K)
    {u f : H} (p : Shield.Alarm.Profile h u f hs) :
    0 ≤ ⟪f,u⟫_ℝ ∧ ⟪f,u⟫_ℝ ≤ ⟪f,value (U f)⟫_ℝ ∧
      ⟪f,value (U f)⟫_ℝ ≤ κ⁻¹ * ⟪f,value (K f)⟫_ℝ := by
  let z := sectionOf u p.du p.gradient
  have he : Q hs h z z ≤ source f z := by
    rw [diagonal]
    exact p.form.trans_eq (real_inner_comm _ _)
  exact weak_solution_form_order_of_energy (Q hs h) (Q hs 0) hk (Q_symm _ _)
    (Q_symm _ _) (free_pos hs) (small hs hk' hh) (source f) z (U f) (K f)
    he (hU f) (hK f)

/-- The selected weak equation in TeX 4997–5005, with the L⁴ regularity
proved before the truncation step. μ accounts for the normalization
of the limiting added potential. -/
structure Screened (hs : 0 < s) (h : H) (μ : ℝ) (B : X → ℝ) (R : Op) : Prop where
  positive : 0 < μ
  nonnegative : ∀ᵐ x ∂(volume : Measure X), 0 ≤ B x
  four : ∀ f, MemLp (⇑(R f)) 4 volume
  added : ∀ f, Integrable (fun x => B x * R f x)
  equation : ∀ f, hasWeakNegativeLaplacian4 (R f) (fun x =>
    (f - rareEuclideanCorrection hs (R f) : H) x + rareFormFirstSource h B μ (R f) x)

/-- A variational inverse of the massless operator. The output lives in
L², with a weak-gradient lift solving the equation on all of H¹. -/
def IsInverse (hs : 0 < s) (h : H) (P : Op) :=
  ∃ U : H →L[ℝ] V, Solves (h := h) hs U ∧ P = value.comp U

/-- Existence of the free inverse and the inverse with limiting potential. -/
theorem inverses (hs : 0 < s) (hs' : s ≤ 1) (hk : 0 < κ) (hk' : κ ≤ 1)
    (hh : ‖h‖ ≤ (1-κ)*Real.sqrt sobolevSq) :
    (∃ P : Op, IsInverse hs h P) ∧ (∃ K : Op, IsInverse hs 0 K) := by
  obtain ⟨P,hP⟩ := exists_inverse hs hs' hk hk' hh
  obtain ⟨K,hK⟩ := exists_inverse hs hs' zero_lt_one le_rfl
    (by simp : ‖(0:H)‖ ≤ (1-1)*Real.sqrt sobolevSq)
  exact ⟨⟨_,P,hP,rfl⟩,⟨_,K,hK,rfl⟩⟩

variable {μ : ℝ} {B : X → ℝ} {R P K : Op}

theorem order (hk : 0 < κ) (hk' : κ ≤ 1) (hh : ‖h‖ ≤ (1-κ)*Real.sqrt sobolevSq)
    (hr : Screened hs h μ B R) (hp : IsInverse hs h P) (hK : IsInverse hs 0 K) (f : H) :
    0 ≤ ⟪f,R f⟫_ℝ ∧ ⟪f,R f⟫_ℝ ≤ ⟪f,P f⟫_ℝ ∧ ⟪f,P f⟫_ℝ ≤ κ⁻¹ * ⟪f,K f⟫_ℝ := by
  obtain ⟨U,hU,rfl⟩ := hp
  obtain ⟨T,hT,rfl⟩ := hK
  obtain ⟨p⟩ := Shield.Alarm.profile hr.positive B hr.nonnegative (hr.four f)
    (hr.added f) (hr.equation f)
  exact order_of_profile hk hk' hh hU hT p

end Critical.Form