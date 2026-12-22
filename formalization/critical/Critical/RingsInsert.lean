import Critical.RingsKinetic

/-! Each positive increment has two separate bounds on the localization
error. The sharper one charges its heat duration divided by the mesh time,
even when the exponential commutator estimate is outside its small regime. -/
noncomputable section
namespace Critical.Shield.Rings
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance ringsInsertInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
local notation "ν₀" => (volume : Measure UnitTorus)
variable {r s t w k D C B n M : ℝ} {a : RealAxis.HeatSymbol} {z : UnitTorus}
    {G : KineticMatrix} {A : Hamiltonian} {V : UnitTorusOperator}

open scoped ContinuousMap

def embed (V : UnitTorusOperator) : Hamiltonian :=
  V.toLinearMap.comp UnitTorusDomain.subtype

def fee (B M : ℝ) := 4*B^2*(4096*Real.exp 4*M) + 32*B^2*M

theorem fee_nn (B : ℝ) (hM : 0 ≤ M) : 0 ≤ fee B M := by
  unfold fee
  positivity

structure Insert (V : UnitTorusOperator) (M t n : ℝ) : Prop where
  size : ‖V‖ ≤ M/t
  symm : ∀ u v, ⟪V u,v⟫_ℂ = ⟪u,V v⟫_ℂ
  cost : ∀ {ψ : C(UnitTorus,ℝ)} {k : ℝ}, Decay.Gauge ψ k → t/n^2*(4*k)^2 ≤ 1 →
    Decay.Cost V ψ (k^2*Decay.fee M n)
  vanish : ∀ {q : UnitTorus → ℝ} {a b : ℝ} {u v : UnitTorusDomain},
    Decay.Separate q (Real.sqrt t) a b u v → ⟪V (u:UnitTorusL2),(v:UnitTorusL2)⟫_ℂ = 0

theorem physical {Z : Type} [MeasurableSpace Z] {β τ N : ℝ} {g : Setup β}
    (p : Paint Z) (r : Mesh g N τ) (hn : 0 < n) (d : Sample Z) (ω : Z)
    (j : ℕ) (x : Cells.Mask ((p.flow r hn).cells j)) :
    Insert (((p.flow r hn).layer d j).U x ω) g.M (r.t (j+1)) n := by
  let l := (p.flow r hn).layer d j
  have ht := r.pos (j+1)
  have hc := Decay.cells ((p.masks r).cell j) x ω
  refine ⟨?_,(l.mask x ω).correction_symmetric _ _ _,?_,?_⟩
  · have hb : ‖l.Φ‖ ≤ 1 := by
      exact (Screen.CutHeat.of_radius (div_pos ht (sq_pos_of_pos hn))
        (by positivity : 0 < Real.sqrt (r.t (j+1))/20) (χ_measurable _) (χ_range _)
        (χ_inner ht)).contract
    refine ((l.mask x ω).correction_norm g.M (r.t (j+1)) l.Φ).trans ?_
    have h := div_nonneg g.nonneg ht.le
    rw [abs_of_nonneg h]
    exact mul_le_of_le_one_right h (pow_le_one₀ (norm_nonneg _) hb)
  · intro ψ k h hs
    exact Decay.insertion h g.nonneg ht (div_pos ht (sq_pos_of_pos hn)) rfl hs
      (χ_measurable _) (χ_range _) hc
  intro q a b u v h
  exact h.layer_change p r hn d ω j (by rw [Real.sq_sqrt ht.le]; linarith only [ht]) x

theorem entry_norm (V : UnitTorusOperator) (u v : UnitTorusL2) :
    |(⟪V u,v⟫_ℂ).re| ≤ ‖V‖*‖u‖*‖v‖ :=
  (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (V.le_opNorm u) (norm_nonneg _)))

namespace Gate
variable (d : Gate z s B) (u : UnitTorusDomain)

theorem op_cost (hc : 0 ≤ C) (hv : ∀ u v, ⟪V u,v⟫_ℂ = ⟪u,V v⟫_ℂ)
    (he : Decay.Cost V d.p.logarithm C) :
    defect (embed V) d.p.cut u ≤ 4*C*‖(u:UnitTorusL2)‖^2 := by
  have hh : Decay.Error (embed V) d.p.logarithm C := by
    intro u v hv'
    change (⟪V (v:UnitTorusL2),(v:UnitTorusL2)⟫_ℂ).re -
      (⟪Decay.weight d.p.logarithm (V (u:UnitTorusL2)),(v:UnitTorusL2)⟫_ℂ).re ≤ _
    rw [hv']
    exact he.error hv _
  exact ims hc (fun u v => hv u v) hh d.p.as_weight d.p.contract u

theorem initial {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (L : ℝ) (i : Cutoff) (c : ℝ) (D : Kinetic) (x : Ω × ℝ) :
    defect (embed ((Seed.sample φ W L i c D).V x)) d.p.cut u ≤ 0 := by
  have hh := d.op_cost u (le_refl 0) ((Seed.sample φ W L i c D).symm x)
    (Decay.Cost.locality (Shield.seed_commutes φ W L i c D x _))
  simpa only [mul_zero,zero_mul] using hh

theorem crude (V : UnitTorusOperator) :
    defect (embed V) d.p.cut u ≤ 2*‖V‖*‖(u:UnitTorusL2)‖^2 := by
  have hh (v w : UnitTorusDomain) (hv : ‖(v:UnitTorusL2)‖ ≤ ‖(u:UnitTorusL2)‖)
      (hw : ‖(w:UnitTorusL2)‖ ≤ ‖(u:UnitTorusL2)‖) :
      |(⟪embed V v,(w:UnitTorusL2)⟫_ℂ).re| ≤ ‖V‖*‖(u:UnitTorusL2)‖*‖(u:UnitTorusL2)‖ :=
    (entry_norm V v w).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hv (norm_nonneg _)) hw (norm_nonneg _) (by positivity))
  have h := d.p.contract u
  unfold defect
  linarith only [(abs_le.mp (hh _ _ h h)).2,
    (abs_le.mp (hh _ _ le_rfl ((d.p.contract _).trans h))).1]

theorem insert_cost (hs : 0 < s) (hM : 0 ≤ M) (ht : 0 < t) (hn : 0 < n)
    (h : Insert V M t n) :
    s^2*defect (embed V) d.p.cut u ≤ fee B M/n^2*‖(u:UnitTorusL2)‖^2 := by
  have hk := pow_le_pow_left₀ (mul_nonneg d.pos hs.le) d.scale 2
  rw [mul_pow] at hk
  unfold fee
  rw [add_div]
  rcases le_or_gt (t/n^2*(4*d.k)^2) 1 with hh|hh
  · have he := h.cost (d.p.gauge d.pos) hh
    refine (mul_le_mul_of_nonneg_left
      (d.op_cost u (by unfold Decay.fee; positivity) h.symm he) (sq_nonneg _)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg ?_ (by positivity)) (sq_nonneg _)
    calc
      _ = 4*(d.k^2*s^2)*(4096*Real.exp 4*M)/n^2 := by unfold Decay.fee; ring
      _ ≤ _ := by gcongr
  rw [div_mul_eq_mul_div] at hh
  have hh' := (lt_div_iff₀ (sq_pos_of_pos hn)).mp hh
  rw [one_mul] at hh'
  refine (mul_le_mul_of_nonneg_left (d.crude u V) (sq_nonneg _)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le (by positivity) ?_) (sq_nonneg _)
  calc
    _ ≤ s^2*(2*(M/t)) := by gcongr; exact h.size
    _ ≤ 32*B^2*M/n^2 := by
      rw [show s^2*(2*(M/t)) = 2*s^2*M/t by ring,div_le_div_iff₀ ht (by positivity)]
      calc
        _ ≤ 2*s^2*M*(t*(4*d.k)^2) := mul_le_mul_of_nonneg_left hh'.le (by positivity)
        _ = 32*(d.k^2*s^2)*M*t := by ring
        _ ≤ _ := by gcongr

end Gate
end Critical.Shield.Rings
