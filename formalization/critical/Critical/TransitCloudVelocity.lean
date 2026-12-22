import Critical.TransitCloudActive

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitCloudVelocityInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot
namespace Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def combined (h : s.Room w) (v : Input) (U : ℕ → (ℕ → Ω) → UnitTorusOperator)
    (z : ℕ → Ω) (l : ℕ) := h.jet v s.surface l z + U l z

theorem Propagates.transfers (h : s.Room w) {i : ℕ} {v : Input}
    {U : ℕ → (ℕ → Ω) → UnitTorusOperator} (e : Propagates h v U i j) (hi : i ≤ j) :
    ∀ᵐ z ∂((ν₀).restrict (h.safe j)), let D := combined h v U z
      D j - D i = ∑ l ∈ Finset.Ico i j, s.update l (h.maskRate l z v (D l)) := by
  filter_upwards [e.moved_eq h hi] with z hz
  dsimp only [combined]
  rw [hz,update_sum h hi]
  simp only [amplitudeAt,effect,add_sub_cancel,signal]

theorem local_input {Y : Type} [MeasurableSpace Y] {δ : ℝ} (a b : Contact Y δ) (z : Y)
    {τ M E F H : ℝ} {hτ : 0 < τ}
    (he : a.b.ref.D = b.b.ref.D) {f : UnitTorusL2}
    (hp : Prefilter hτ M E (returned a b z f)) (hf : ‖a.G z f‖ ≤ F)
    (v : State) (V U : UnitTorusOperator) (hV : ‖(V-U) (a.G z f)‖ ≤ H) :
    let T := sandwich b z v U
    a.base^2 * |(⟪sandwich a z v V f,f⟫_ℂ).re| ≤
      b.base^2 * (Real.sqrt (Shot.energy hτ T) * M^2 + ‖T‖ * (E*(2*M+E))) + F * H := by
  intro T
  have hr := congrArg norm (restart a b z he v V U f f)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),norm_inner_symm] at hr
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (sq_nonneg _)).trans
    (hr.le.trans ((norm_sub_le _ _).trans (add_le_add ?_ ?_)))
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hp.bound hp T) (sq_nonneg _)
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul hf hV
      (norm_nonneg _) ((norm_nonneg _).trans hf))

end Shot
namespace Room
variable (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < s.grid.k)
    (z : ℕ → Ω) (v : Input) (D : ℕ → UnitTorusOperator)
local notation "c₀" => h.faceContact hj
local notation "d₀" => h.faceContact hi
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)
local notation "γ" => 10*q.setup.δ

def pairedBudget (C ε U : ℝ) :=
  let T := sandwich (d₀) z v.2.1 (D i)
  let F := columnSize (c₀) C
  let L := C+(Shot.price s i j*F+(2/(c₀).S+2/(d₀).S)*F)
  let R := t₀*Real.sqrt (ε/γ)
  let E := Shot.price s i j*(leak ⌊A⌋₊ * F + R)
  ((d₀).base^2 * (Real.sqrt (Shot.energy (div_pos (s.grid.pos (i+1)) (by norm_num : (0:ℝ) < 16)) T)
    * L^2 + ‖T‖ * (E*(2*L+E))) + F*(‖D j-D i‖*R + U*(F+R)))/t₀

theorem paired_test {C ε R : ℝ} (he : 0 ≤ ε) (x : UnitTorus) (hij : i ≤ j)
    (hv : h.Vacant z x R (t₁/16) i j)
    (hp : ∀ a, Prefilter (div_pos (s.grid.pos (i+1)) (by norm_num : (0:ℝ) < 16))
        C 0 ((m.probes (Real.sqrt t₀)).p a x))
    (hr : ∀ a, Local.Ritz h.symbol (h.layer j z) t₀ ε (testing R x)
        Set.univ ((m.probes (Real.sqrt t₀)).p a x))
    {M : ℕ → ℝ} (hm : h.ActiveMajor z v D x R i j M)
    (ht : D j-D i = ∑ l ∈ Finset.Ico i j, s.update l (h.maskRate l z v (D l))) :
    ‖h.insertedVector hj z v (D j) x‖ ≤ h.pairedBudget hj hi z v D C ε (payment s i j M) := by
  have hd : 0 < γ := mul_pos (by norm_num) q.setup.pos
  have hs : ∀ u v : UnitTorusDomain,
      ⟪h.layer j z u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),h.layer j z v⟫_ℂ :=
    (h.stage j).symmetric (restore W z)
  have heq : (c₀).b.ref.D = (d₀).b.ref.D :=
    (h.kinetic_stage j).trans (h.kinetic_stage i).symm
  have hu : t₁/16 ≤ (c₀).S/16 := by
    rw [h.face_time hj]
    exact div_le_div_of_nonneg_right (s.grid.increasing (Nat.succ_le_succ hij) hj) (by norm_num)
  have hu' : t₁/16 ≤ (d₀).S/16 := by rw [h.face_time hi]
  rw [pi_norm_le_iff_of_nonempty]
  intro a
  let f := (m.probes (Real.sqrt t₀)).p a x
  have hf := h.prefilter_solution hj z hij hv he (hp a) (hr a)
  rw [h.potential,h.potential] at hf
  obtain ⟨hb,hc⟩ := move_prefilter (c₀) (d₀) z hu hu' (hp a) hf
  obtain ⟨u,h₁,h₂⟩ := (hr a).approx (s.grid.pos _) hd he (h.gap hj z) hs (h.face_solve hj z f)
  have hh := h.patch_bound z v D hm h₁ hc h₂ ht
  change ‖h.insertedRate hj z v (D j) f‖ ≤ _
  rw [Real.norm_eq_abs,insertedRate,abs_div,abs_of_pos (s.grid.pos _),abs_mul,
    abs_of_nonneg (sq_nonneg _)]
  exact div_le_div_of_nonneg_right
    (local_input (c₀) (d₀) z heq hb hc v.2.1 (D j) (D i) hh) (s.grid.pos _).le

end Room

end Gauge
end Critical.Shield.Method.Vary
