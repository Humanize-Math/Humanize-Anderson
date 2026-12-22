import PaperAlignment.PowerPeakResult
import PaperAlignment.ClusterComplete

noncomputable section
namespace Critical.Shield.Spatial.PulsePeak
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
open Alarm.OffBall Method Method.Cloud Metric Classical
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable {I : Type} [DecidableEq I] {β τ A D d H M κ c : ℝ} {s : Setup β}
  {r : Mesh s A τ} {E : I → Set (ℕ → Ω)} {x : I → UnitTorus} {R : I → ℝ}

theorem regions_indep {i : I} (T : Finset I)
    (hi : MeasurableSet[(rawInfo W (closedBall (x i) (R i))).space] (E i))
    (hm : ∀ j ∈ T, MeasurableSet[(rawInfo W (closedBall (x j) (R j))).space] (E j))
    (hd : ∀ j ∈ T, R i+R j < dist (x i) (x j)) :
    IndepSet (E i) (⋂ j ∈ T, E j) ν₀ := by
  let V := (closedBall (x i) (R i))ᶜ
  have hh : Indep (rawInfo W (closedBall (x i) (R i))).space (rawInfo W V).space ν₀ :=
    rawRead_indep W disjoint_compl_right
  refine hh.indepSet_of_measurableSet hi (MeasurableSet.biInter T.countable_toSet (fun j hj => ?_))
  refine rawInfo_mono ?_ _ (hm j hj)
  intro z hz h
  have hu := Metric.mem_closedBall.mp h
  have hv := Metric.mem_closedBall.mp hz
  exact (not_le_of_gt (hd j hj)) ((dist_triangle _ z _).trans
    (add_le_add ((dist_comm _ _).le.trans hu) hv))

theorem pairwise_indep
    (hm : ∀ j, MeasurableSet[(rawInfo W (closedBall (x j) (R j))).space] (E j))
    (hd : Pairwise fun i j => R i+R j < dist (x i) (x j)) : iIndepSet E ν₀ := by
  refine (iIndepSet_iff_meas_biInter
    (fun j => (rawInfo W _).le _ (hm j))).mpr ?_
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [Finset.set_biInter_insert,Finset.prod_insert hi,← ih]
    exact (regions_indep T (hm i) (fun j _ => hm j)
      (fun j hj => hd (fun h => hi (h ▸ hj)))).measure_inter_eq_mul

def Neighbour (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (p : UnitTorus) (r M κ c H A : ℝ) (E : Set (ℕ → Ω)) :=
  MeasurableSet[(rawInfo W (closedBall p (M*r))).space] E ∧
  (ν₀).real E ≤ Real.exp (-c*A) ∧
  ∀ y : UnitTorus, ∀ F, MeasurableSet[(rawInfo W (closedBall y (κ*r))).space] F →
    (ν₀).real (E ∩ F) ≤ Real.exp (-c*A)*(ν₀).real F + Real.exp (-H*A)

theorem arrangement {V : ℕ → Set (ℕ → Ω)} {x : ℕ → UnitTorus} {n : ℕ}
    (hM : 0 < M) (T : Finset ℕ) (ht : ∀ j ∈ T, j < r.k)
    (he : ∀ j ∈ T, Neighbour W (x j) (Real.sqrt (r.t (j+1))) M κ c H A (V j))
    (hsep : ∀ l j, l+n < j → j < r.k →
      (3*M)*Real.sqrt (r.t (l+1)) ≤ κ*Real.sqrt (r.t (j+1))) :
    Cloud.control ν₀ V x (fun j => 2*M*Real.sqrt (r.t (j+1)))
      (Real.exp (-c*A)) (Real.exp (-H*A)) n T := by
  intro i hi U hu hl hs
  rcases hs with ⟨hg,y,hy⟩|hf
  · refine (he i hi).2.2 y _ (MeasurableSet.biInter U.countable_toSet (fun j hj => ?_))
    have hj' : j ∈ insert i U := Finset.mem_insert_of_mem hj
    have hh := hsep j i (hg j hj' i (Finset.mem_insert_self _ _) (hl j hj)) (ht i hi)
    refine rawInfo_mono ?_ _ (he j (hu hj)).1
    intro z hz
    refine Metric.mem_closedBall.mpr ((dist_triangle _ (x j) _).trans ?_)
    have hx : dist (x j) y ≤ 2*M*Real.sqrt (r.t (j+1)) := hy _ hj'
    exact (add_le_add (Metric.mem_closedBall.mp hz) hx).trans (by linarith only [hh])
  have hd (j) (hj : j ∈ U) :
      M*Real.sqrt (r.t (i+1))+M*Real.sqrt (r.t (j+1)) < dist (x i) (x j) := by
    have hh : 2*M*Real.sqrt (r.t (i+1)) < dist (x i) (x j) := hf j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self _ _) (hl j hj)
    have h₀ : Real.sqrt (r.t (j+1)) ≤ Real.sqrt (r.t (i+1)) := Real.sqrt_le_sqrt (r.increasing (Nat.succ_le_succ (hl j hj).le) (ht i hi))
    linarith only [hh,mul_le_mul_of_nonneg_left h₀ hM.le]
  have hi' := regions_indep (R:=fun j => M*Real.sqrt (r.t (j+1))) U
    (he i hi).1 (fun j hj => (he j (hu hj)).1) hd
  rw [Cloud.simultaneous,Measure.real,hi'.measure_inter_eq_mul,ENNReal.toReal_mul]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (he i hi).2.1 measureReal_nonneg)
    (Real.exp_pos _).le
end Critical.Shield.Spatial.PulsePeak
end


noncomputable section
namespace Critical.Shield.Spatial.PulsePeak
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
open Alarm.OffBall Method Method.Cloud Metric Classical
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable {I : Type} [DecidableEq I] {β τ A D d H M κ c : ℝ} {s : Setup β}
  {r : Mesh s A τ} {E : I → Set (ℕ → Ω)} {x : I → UnitTorus} {R : I → ℝ}

def ArrayLocal (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (r : Mesh s A τ) (Y : ∀ j, Fin (r.tiles j).n → Set (ℕ → Ω))
    (M κ c H : ℝ) :=
  ∀ j < r.k, ∀ i, Neighbour W ((r.tiles j).center i) (Real.sqrt (r.t (j+1))) M κ c H A (Y j i)

variable {Y : ∀ j, Fin (r.tiles j).n → Set (ℕ → Ω)}

theorem priced_levels (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (s : Setup β) {H : ℝ} (hH : 0 ≤ H) (hM : 0 < M) (hκ : 0 < κ) (hc : 0 < c) :
    ∃ J : ℕ, 0 < J ∧ ∀ d : ℕ, ∀ᶠ A in atTop, ∀ {τ : ℝ} (r : Mesh s A τ)
      (Y : ∀ j, Fin (r.tiles j).n → Set (ℕ → Ω)),
      (∀ j < r.k, ((r.tiles j).n:ℝ) ≤ Real.exp (5*A)) →
      ArrayLocal W r Y M κ c (H+10) →
      (ν₀).real {z | ¬ PointCount r Y (A^d-2) J z} ≤ Real.exp (-H*A) := by
  obtain ⟨n,hsep⟩ := Method.shrink s (3*M) hκ
  obtain ⟨k,hk⟩ := exists_nat_gt ((H+10)/c)
  have hk' : 0 < k := by exact_mod_cast (show (0:ℝ) < k from lt_trans (by positivity) hk)
  let J := (n+1)*k*k
  refine ⟨J+1,by omega,fun d => ?_⟩
  filter_upwards [Cloud.cost s hH J d,eventually_ge_atTop (k:ℝ),eventually_ge_atTop (1:ℝ)]
    with A ha hu hA τ r Y hcount hy
  have hp := zero_lt_one.trans_le hA
  refine (point_count r Y J (by positivity : 0 < A^d) (Real.exp_pos (-(H+9)*A)).le
    (Real.exp_pos _).le hcount ?_).trans (ha r A le_rfl)
  intro u T ht hcard
  have hs := arrangement (r:=r) (x:=fun j => (r.tiles j).center (u j)) (V:=fun j => Y j (u j))
    hM T (fun j hj => Nat.lt_of_succ_lt (ht j hj))
    (fun j hj => hy _ (Nat.lt_of_succ_lt (ht j hj)) _) (hsep r)
  have h₀ := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hp.le)
  refine (Cloud.crowded hs (Real.exp_pos _).le h₀ (Real.exp_pos _).le (fun _ => by positivity) k hk'
    hcard).trans ?_
  have he : Real.exp (-c*A)^k ≤ Real.exp (-(H+10)*A) := by
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ hc).mp hk).le hp.le]
  refine (add_le_add he le_rfl).trans ?_
  rw [← one_add_mul]
  refine (mul_le_mul_of_nonneg_right (show 1+(k:ℝ) ≤ Real.exp A by
    linarith only [hu,Real.add_one_le_exp A]) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1;ring

theorem single_layer {D : ℝ} (hM : 0 < M) (hd : 1 ≤ D)
    (hy : ArrayLocal W r Y M κ c H) (j : ℕ) (hj : j < r.k) (k : ℕ) :
    (ν₀).real {z | ¬ (r.tiles j).localCount (fun i => z ∈ Y j i) D
      ((k:ℝ)*(2*(2*M+1)+1)^4)} ≤
      ((r.tiles j).n:ℝ)*(((5*D)^4)^k*Real.exp (-c*A)^k) := by
  let w := Real.sqrt (r.t (j+1))
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  have hu : w ≤ 1 := Real.sqrt_le_one.mpr (r.unit _ hj)
  refine local_price (r.tiles j) (Y j) (Y j) hw hu (by positivity : 0 ≤ 2*M)
    (Real.exp_pos _).le (fun _ => Set.Subset.rfl) (fun i => (hy _ hj i).2.1) k ?_ hd
  intro u hfar
  refine pairwise_indep (R:=fun _ => M*w) (x:=fun i => (r.tiles j).center (u i))
    (fun i => (hy _ hj _).1) ?_
  intro i l hil
  exact lt_of_eq_of_lt (by unfold w;ring) (hfar hil)
end Critical.Shield.Spatial.PulsePeak
end
