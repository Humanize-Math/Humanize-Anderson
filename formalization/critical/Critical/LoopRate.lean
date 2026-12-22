import Critical.LoopWindow

/-! A power bound uniform over two independent choices of
measurement time, physical mass, reference and kinetic matrix. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 260000
variable {T U K D : ℝ} {f g : ℝ → ℝ}
open PAM4D FixedMass Modes
variable {a b η τ : ℝ} {G Q : KineticMatrix}
variable (m : UnitTorusMollifier) {L ε ℓ : ℝ} {k : Grid 4}

variable {N δ B : ℝ}

def allowance (m : UnitTorusMollifier) (B : ℝ) :=
  8*(imageCost+1) + 128*m.radius^2 + 66*(4+|B|)

theorem Window.rate (h : Window N ℓ) (hn : 1 ≤ N) (hl : N ≤ L) (hd : δ ≤ 1/100)
    (B : ℝ) : budget m L ℓ (2/Real.sqrt N) B ≤ allowance m B * N^(-δ) := by
  have hh := image_nonneg
  have h₁ := mul_le_mul_of_nonneg_left (h.mesh hn hl hd)
    (show 0 ≤ 8*(imageCost+1) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (h.ultraviolet hn hd)
    (show 0 ≤ 128*m.radius^2 by positivity)
  unfold allowance budget
  rw [← mul_div_assoc] at h₁
  rw [← mul_div_assoc,mul_one] at h₂
  rw [add_mul,add_mul (8*(imageCost+1))]
  exact add_le_add (add_le_add h₁ h₂) (h.log_cost hn hd B)

theorem uniform_part :
    ∃ B : ℝ, ∀ᶠ N in atTop, ∀ {M t δ D : ℝ} {Q G : KineticMatrix},
      N ≤ M → Window N (Real.exp (t+M)) → δ ≤ 1/100 →
      matrixCube Q (2/Real.sqrt N) → matrixCube G (2/Real.sqrt N) →
      0 < D → D ≤ 1 → D * Real.sqrt G.det = d₀ →
      HasSum (lattice m (Real.exp (-M)) (Real.exp (2*t)) Q)
        (sumZ m (Real.exp (-M)) (Real.exp (2*t)) Q) ∧
      |sumZ m (Real.exp (-M)) (Real.exp (2*t)) Q - (D*(t+M)+D*B)| ≤
        allowance m B * N^(-δ) := by
  obtain ⟨B,hB⟩ := matrix_part m
  refine ⟨B,?_⟩
  filter_upwards [eventually_ge_atTop (4096:ℝ),eventually_ge_atTop (8*m.radius)]
    with N hn hx
  intro M t δ D Q G hm hw hd hQ hG hD h₁ h₂
  have hp : N ≤ Real.exp M := by linarith only [hm,Real.add_one_le_exp M]
  have hs : 64 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith only [hn])
  have he : 2/Real.sqrt N ≤ 1/32 :=
    (div_le_iff₀ (by linarith only [hs])).mpr (by linarith only [hs])
  obtain ⟨hz,ha⟩ := hB (Real.exp_pos M) (hx.trans hp) hw.positive
    (hw.sizes (by linarith only [hn]) hp) (by positivity) he hQ hG hD h₁ h₂
  have hb := ha.trans (hw.rate m (by linarith only [hn]) hp hd B)
  have hh : ((Real.exp M)⁻¹*Real.exp (t+M))^2 = Real.exp (2*t) := by
    rw [← Real.exp_neg,← Real.exp_add,show -M+(t+M) = t by ring,sq,← Real.exp_add,two_mul]
  rw [hh,← Real.exp_neg] at hz hb
  rw [Real.log_exp,mul_add D (t+M)] at hb
  exact ⟨hz,hb⟩

end Critical.TwoLoop.Return
