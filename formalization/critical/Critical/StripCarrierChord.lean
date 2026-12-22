import Critical.AlarmBridgeHold

/-! A direct bound on the difference of the two measurements implies
the partition formulation. Use one interval and charge the full error
at its end. The auxiliary chord only represents the endpoint data.
The estimate along the physical flow is required separately. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric Secant LinearFlow MeasureTheory
open scoped NNReal Topology
set_option maxHeartbeats 260000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def constantField (v : E) : StripField E where
  v _ _ := v
  C := ‖v‖₊
  K := 0
  bound _ _ := le_rfl
  lip _ := LipschitzWith.const v
  cont _ := continuous_const

theorem StripChain.chord_exists {N : ℝ} (hn : 0 < N) (x y : E) :
    ∃ p : StripChain E (-(2*N)) (-N), p.n = 1 ∧ p.node x p.n = y := by
  let v := N⁻¹ • (y-x)
  let p : StripChain E (-(2*N)) (-N) := {
    n := 1
    time := fun i => if i = 0 then -(2*N) else -N
    start := rfl
    stop := rfl
    order := by
      intro i j h
      dsimp only
      split_ifs <;> first | exact le_rfl | linarith | omega
    field := fun _ => constantField v }
  refine ⟨p,rfl,?_⟩
  let f := p.piece x 0
  let g := fun t => f t - (t-p.time 0) • v
  have hd (t) (ht : t ∈ p.arc 0) : HasDerivAt g 0 t := by
    have hh : HasDerivAt f v t := p.solves x ht
    simpa [g] using hh.sub (((hasDerivAt_id' t).sub_const (p.time 0)).smul_const v)
  have he := (convex_Icc (p.time 0) (p.time 1)).norm_image_sub_le_of_norm_deriv_le
    (f := g) (C := 0) (fun u hu => (hd u hu).differentiableAt)
    (fun u hu => by rw [(hd u hu).deriv,norm_zero])
    (left_mem_Icc.mpr (p.le 0)) (right_mem_Icc.mpr (p.le 0))
  rw [zero_mul] at he
  have he := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))
  dsimp only [g,f] at he
  rw [p.left,sub_self,zero_smul,sub_zero,p.initial,
    show p.time 1-p.time 0=N by change -N - -(2*N) = N;ring] at he
  unfold v at he
  rw [smul_inv_smul₀ hn.ne',sub_eq_iff_eq_add] at he
  change p.piece x 0 (p.time 1) = y
  rw [he]
  abel

theorem StripChain.carrier_of_bound {N K κ : ℝ} (hn : 1 ≤ N) (hk : 1 ≤ K)
    (x y : Body) {a b : Fast} (h : ‖a-b‖ ≤ Real.exp (-(8*κ)*N)) :
    ∃ (p : StripChain Body (-(2*N)) (-N)), p.node x p.n = y ∧
      ∃ F z, p.Carrier x a b F z K κ := by
  obtain ⟨p,hp,he⟩ := StripChain.chord_exists (zero_lt_one.trans_le hn) x y
  let z := fun i : ℕ => if i = 0 then b else a
  refine ⟨p,he,(fun _ _ => b),z,?_,rfl,?_,?_,?_⟩
  · rw [hp,Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ hn)
  · simp [hp,z]
  · intro i _ t _
    refine ⟨⟨1,zero_lt_one,univ,univ_mem,fun _ _ _ _ => by simp [dist_nonneg]⟩,?_⟩
    intro r hr
    refine ⟨univ,univ_mem,?_⟩
    filter_upwards [self_mem_nhdsWithin] with h hh u _
    have hh' : 0 < h := hh
    have hr' := (mul_pos (zero_lt_one.trans_le hk) (Real.exp_pos _)).trans hr
    exact (dist_self b).le.trans (mul_pos hr' hh').le
  intro i hi
  rw [hp] at hi
  have hi' : i = 0 := by omega
  simpa [hi',z] using h

end Critical.Trajectory
