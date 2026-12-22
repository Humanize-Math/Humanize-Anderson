import Critical.AlarmMaskCompensate
import Critical.AlarmMaskPair

/-! Geometric bounds for all fixed delays and convergence of the
compensated second input, including a moving kinetic matrix. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Series
variable (x : Series v z)

def depth : ℕ → ℝ
  | 0 => 1
  | j+1 => x.scale j

theorem depth_pos (i : ℕ) : 0 < x.depth i := by
  cases i with
  | zero => exact zero_lt_one
  | succ i => exact x.positive i

theorem depth_limit (hj : Tendsto (fun n => (v n).j) atTop atTop) (i : ℕ) :
    Tendsto (fun n => ((x.track n).level i).s/(v n).time) atTop (𝓝 (x.depth i)) := by
  cases i with
  | zero => exact x.current
  | succ i => exact x.ratio hj i

def radii (d j : ℕ) := Real.sqrt (x.depth (d+j))

theorem radii_pos (d j : ℕ) : 0 < x.radii d j :=
  Real.sqrt_pos.mpr (x.depth_pos _)

theorem radii_square (d j : ℕ) : x.radii d j ^ 2 = x.depth (d+j) :=
  Real.sq_sqrt (x.depth_pos _).le

theorem radii_small (d j : ℕ) : x.radii d j ≤ (shrink q)⁻¹*shrink q^j := by
  have ha := shrink_pos q
  have he := (shrink_lt q).le
  rw [← div_eq_inv_mul,le_div_iff₀ ha]
  by_cases h : d+j = 0
  · have hj : j = 0 := by omega
    rw [radii,h,depth,Real.sqrt_one,one_mul,hj,pow_zero]
    exact he
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero h
  have hu : x.α ≤ 1 := le_of_tendsto x.phase (.of_forall fun n => (v n).phase_mem.2)
  have hh : x.radii d j ≤ shrink q^i := by
    refine le_of_sq_le_sq ?_ (pow_nonneg ha.le _)
    rw [radii_square,hi,depth,scale,← pow_mul,Nat.mul_comm i,pow_mul,shrink_sq,
      inv_pow,div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (pow_nonneg (add_pos zero_lt_one
      q.setup.ratio).le _)) hu
  exact (mul_le_mul_of_nonneg_right hh ha.le).trans ((pow_succ _ _).symm.le.trans
    (pow_le_pow_of_le_one ha.le he (by omega)))

theorem compensated (hr : ∀ n, (v n).p.Origin W φ L B)
    (a : TestingScale (windows v z))
    {G : ℕ → KineticMatrix} (hg : ∀ n, matrixCube (G n) (1/8))
    (hn : Tendsto G atTop (𝓝 1)) (hα : a.α ≤ 1/4) (d : ℕ) (f : EuclideanRealL2)
    {s : ℕ → ℝ} {σ : ℝ} (hs : ∀ n, 0 < s n) (hp : 0 < σ)
    (ht : Tendsto (fun n => s n/(v n).time) atTop (𝓝 σ)) :
    Tendsto (fun n => Compensate.op (hg n) (hs n) hα ((x.track n).u d f) -
      (windows v z n).view.adjoint (rareEuclideanHeatAtTime ((1-a.α)*σ) (x.R d f))) atTop
      (𝓝 0) := by
  have hγ : 0 < 1-a.α := by linarith only [hα]
  have hc := Window.heat_compact a.period hs hp hγ ht
    (fun n => (x.track n).u_real (hr n) d f) (x.bound d f)
    (fun k => (x.limits d).weak k f) (fun _ => x.tight hr (small_radius a) f d)
  obtain ⟨e,he,hh⟩ := cube_error hn
  have hs' : Tendsto s atTop (𝓝 0) := by
    have hu := ht.mul a.vanishing
    rw [mul_zero] at hu
    exact hu.congr' (.of_forall fun n => div_mul_cancel₀ _ (windows v z n).pos.ne')
  have hm := (hs'.add (he.const_mul 16)).mul_const ((10*q.setup.δ)⁻¹*‖f‖)
  rw [mul_zero,add_zero,zero_mul] at hm
  refine hc.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hm)
  rw [dist_comm,dist_eq_norm,sub_sub_sub_cancel_right,← ContinuousLinearMap.sub_apply]
  have h := Compensate.op_bound (hg n) (hs n) hα (hh n).1 (hh n).2
  exact ((Compensate.op (hg n) (hs n) hα -
    terminalSmoothing (1-a.α) (s n) hγ.le (hs n)).le_of_opNorm_le h _).trans
    (mul_le_mul_of_nonneg_left (x.bound d f n) ((norm_nonneg _).trans h))

end Series
end Critical.Shield.Alarm

