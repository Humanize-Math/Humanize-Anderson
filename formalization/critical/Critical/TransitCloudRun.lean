import Critical.TransitCloudProgram

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitCloudRunInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Room
variable (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < s.grid.k)
    (z : ℕ → Ω) (v : Input) (D : ℕ → UnitTorusOperator)
local notation "c₀" => h.faceContact hj
local notation "d₀" => h.faceContact hi
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)
local notation "γ" => 10*q.setup.δ

theorem sensor_paired_test {C ε R : ℝ} (he : 0 ≤ ε) (x : UnitTorus) (hij : i ≤ j)
    (hv : h.Vacant z x R (t₁/16) i j)
    (hp : ∀ a, Prefilter (div_pos (s.grid.pos (i+1)) (by norm_num : (0:ℝ) < 16))
        C 0 (h.sensorInput hj z ((m.probes (Real.sqrt t₀)).p a x)))
    (hr : ∀ a, Local.Ritz h.symbol (h.layer j z) t₀ ε (testing R x)
        Set.univ (h.sensorInput hj z ((m.probes (Real.sqrt t₀)).p a x)))
    {M : ℕ → ℝ} (hm : h.ActiveMajor z v D x R i j M)
    (ht : D j-D i = ∑ l ∈ Finset.Ico i j, s.update l (h.maskRate l z v (D l))) :
    ‖h.sensorInserted hj z v (D j) x‖ ≤ h.pairedBudget hj hi z v D C ε (payment s i j M) := by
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
  let f := h.sensorInput hj z ((m.probes (Real.sqrt t₀)).p a x)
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

namespace Room

variable (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < j)
    (z : ℕ → Ω) (v : Input) (V : ℕ → UnitTorusOperator)
local notation "d₀" => h.faceContact (hi.trans hj)
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)

def Follows (i j : ℕ) : Prop :=
  ∀ l ∈ Finset.Ico i j, V (l+1) = V l + s.update l (h.maskRate l z v (V l))

theorem charges {l : ℕ} (ha : h.Follows z v V i j) (hil : i ≤ l) (hlj : l ≤ j) :
    V l - V i = ∑ k ∈ Finset.Ico i l, s.update k (h.maskRate k z v (V k)) := by
  rw [← Finset.sum_Ico_sub V hil]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hk
  rw [ha k (Finset.mem_Ico.mpr ⟨hl,hu.trans_le hlj⟩),add_sub_cancel_left]

def cascadeCost (d n : ℕ) (K η C ε Z : ℝ) :=
  let T := sandwich (d₀) z v.2.1 (V i)
  let H := Real.sqrt (Shot.energy (div_pos (s.grid.pos (i+1))
    (by norm_num : (0:ℝ) < 16)) T)
  (1 + rowGain m A d C ε)^n *
    (compressionCost K β A η Z v + t₀*basicCost q A d C ε H ‖T‖ (2*Z))

theorem cascade_bound {d n k : ℕ} {η C ε Z : ℝ}
    (hC : 0 ≤ C) (he : 0 ≤ ε) (hu : 2 ≤ aperture A n) (hp : Interior s K η C ε n)
    (hk : j ≤ k) (ht : A*t₁ ≤ t₀) (hD : t₀ ≤ A^d*t₁)
    (hs : Cloud.CompactPast s.grid (fun l => h.mask l z) k n d A)
    (x : UnitTorus) (hv : h.Vacant z x (A^2*Real.sqrt t₀) (t₁/16) i j)
    (hc : h.Follows z v V i j) (hZ : ∀ l ∈ Finset.Icc i j, ‖V l‖ ≤ Z) :
    ‖h.vectorRate j z v (V j) x‖ ≤ h.cascadeCost hj hi z v V d n K η C ε Z := by
  have h₀ := hZ i (Finset.mem_Icc.mpr ⟨le_rfl,hi.le⟩)
  have hz : 0 ≤ Z := (norm_nonneg _).trans h₀
  let T := sandwich (d₀) z v.2.1 (V i)
  let H := Real.sqrt (Shot.energy (div_pos (s.grid.pos (i+1))
    (by norm_num : (0:ℝ) < 16)) T)
  have h₁ : 0 ≤ H := Real.sqrt_nonneg _
  have h₂ : 0 ≤ basicCost q A d C ε H ‖T‖ (2*Z) :=
    basicCost_nonneg q d hC s.pos.le h₁ (norm_nonneg _) (by positivity)
  have h₃ : 0 ≤ compressionCost K β A η Z v := by
    unfold compressionCost
    positivity
  obtain ⟨I,hI,hI',ho⟩ := h.near_layers hj z x hk hD hs
  refine h.nested hj hi ht hu z x hv hI hI' ho v V
    (add_nonneg h₃ (mul_nonneg (s.grid.pos _).le h₂))
    (rowGain_nonneg m d hC s.pos.le) ?_
  intro l hil hlj htl y R hV U hU hM
  have hl := hlj.trans_lt hj
  have h₄ := hZ l (Finset.mem_Icc.mpr ⟨hil.le,hlj⟩)
  have h₅ : ‖V l-V i‖ ≤ 2*Z :=
    (norm_sub_le _ _).trans ((add_le_add h₄ h₀).trans_eq (two_mul _).symm)
  have hτ := s.grid.increasing (Nat.succ_le_succ hlj) hj
  have hG := h.sensor_paired_test hl (hil.trans hl) z v V he y hil.le hV
    (hp.image h hl htl z y) (hp.approximate h hl z y) hM (h.charges z v V hc hil.le hlj)
  have hL : ‖h.sensorInserted hl z v (V l) y‖ ≤ t₀*basicCost q A d C ε H ‖T‖ (2*Z) +
      rowGain m A d C ε * U :=
    hG.trans ((h.one_budget hl hil z v V hC hU (hτ.trans hD) h₅).trans
      (add_le_add (mul_le_mul_of_nonneg_right hτ h₂) le_rfl))
  have hP : compressionCost K β A η ‖V l‖ v ≤ compressionCost K β A η Z v :=
    add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₄) (Real.exp_pos _).le) le_rfl
  have hE := (norm_add_le (h.vectorRate l z v (V l) y - h.sensorInserted hl z v (V l) y)
    (h.sensorInserted hl z v (V l) y)).trans (add_le_add ((hp.comp h hl z v (V l) y).trans hP) hL)
  rwa [sub_add_cancel,← add_assoc] at hE
end Room

namespace Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem Propagates.along (h : s.Room w) {i : ℕ} {v : Input}
    {U : ℕ → (ℕ → Ω) → UnitTorusOperator} (e : Propagates h v U i j) :
    ∀ᵐ z ∂((ν₀).restrict (h.safe j)), h.Follows z v (combined h v U z) i j := by
  have ht := ae_all_iff.mpr (fun l : ℕ => ae_all_iff.mpr (e l))
  filter_upwards [ht] with z hz
  intro l hl
  change h.jet v s.surface l z + s.update l (h.maskRate l z v (h.jet v s.surface l z)) +
    U (l+1) z = _
  rw [hz l hl,effect,map_sub,signal,combined]
  abel

end Shot

end Gauge
end Critical.Shield.Method.Vary
