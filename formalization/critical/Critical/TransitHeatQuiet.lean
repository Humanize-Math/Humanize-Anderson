import Critical.TransitHeatTilePanel

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatQuietInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace Room
open Metric
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable (h : s.Room w)

def Quiet (k d : ℕ) (x : UnitTorus) (z : ℕ → Ω) : Prop :=
  ∀ l < k, s.grid.t k ≤ A^d*s.grid.t (l+1) → ∀ u,
    dist u x ≤ A^2*Real.sqrt (s.grid.t k)+Real.sqrt (s.grid.t (l+1))/10 → h.mask l z u = 0

/-- Only polynomially many cells at any layer can meet the final window
when the restart time and terminal time are polynomially comparable. -/
theorem quiet_ball {τ : ℝ} (hj : j ≤ s.grid.k) (ha : h.Activation j τ) (hp : 0 ≤ τ)
    (d : ℕ) (x : UnitTorus) :
    ∃ S : Set (ℕ → Ω), MeasurableSet S ∧ (ν₀).real S ≤ j*((2*(A^(d+2)+2)+1)^4*τ) ∧
      ∀ z ∉ S, h.Quiet j d x z := by
  let M := A^(d+2)+2
  have ha₀ := s.pos
  have hM : 0 < M := by unfold M; positivity
  classical
  let r l := Real.sqrt (s.grid.t (l+1))
  let p l := s.grid.tiles l
  let I₀ (l : ℕ) := Finset.univ.filter (fun i : Fin (p l).n => x ∈ ball ((p l).center i) (M*r l))
  let U (l : ℕ) := ⋃ i ∈ I₀ l, h.alarmCell l i
  have hm (l) : MeasurableSet (U l) := by
    refine MeasurableSet.biUnion (I₀ l).countable_toSet (fun i _ => ?_)
    exact m.readMask_meas W φ h.data.i s.grid B h.data.c h.data.kinetic
      h.symbol s.rolling_good.2.1.1 l i
  refine ⟨⋃ l ∈ Finset.range j, U l,MeasurableSet.biUnion (Finset.range j).countable_toSet
    (fun l _ => hm l),?_,?_⟩
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    rw [show (j:ℝ)*((2*M+1)^4*τ) = ∑ _ ∈ Finset.range j, (2*M+1)^4*τ by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]]
    refine Finset.sum_le_sum fun l hl => ?_
    have ht := (Finset.mem_range.mp hl).trans_le hj
    have hu : Real.sqrt (s.grid.t (l+1)) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ ht).trans_eq (one_pow _).symm⟩
    have hd : ((I₀ l).card:ℝ) ≤ (2*M+1)^4 := by
      have hh := (p l).overlap (Real.sqrt_pos.mpr (s.grid.pos (l+1))) hu hM x
      simp only [Set.indicator,Finset.sum_boole] at hh
      exact hh
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
      (fun i _ => show (ν₀).real (h.alarmCell l i) ≤ τ from ?_)).trans ?_)
    · rw [alarmCell,m.readMask_real]
      exact ha l (Finset.mem_range.mp hl) i
    · rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hd hp
  · intro z hz l hl ht u hu
    by_contra ht'
    apply hz
    refine Set.mem_biUnion (Finset.mem_range.mpr hl)
      (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ ((p l).label u),?_⟩) ?_)
    · have h₀ : 0 < r l := Real.sqrt_pos.mpr (s.grid.pos _)
      have h₁ : 1 ≤ A := by linarith only [s.large]
      have h₂ : Real.sqrt (s.grid.t j) ≤ A^d*r l := by
        unfold r
        rw [← Real.sqrt_sq (pow_nonneg ha₀.le d),← Real.sqrt_mul (sq_nonneg _)]
        exact Real.sqrt_le_sqrt (ht.trans (mul_le_mul_of_nonneg_right
          (le_self_pow₀ (one_le_pow₀ h₁) (by decide)) (s.grid.pos _).le))
      have h₃ : A^2*Real.sqrt (s.grid.t j) ≤ A^(d+2)*r l := by
        rw [pow_add,mul_comm (A^d),mul_assoc]
        exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
      have hn : dist u ((p l).center ((p l).label u)) ≤ r l := (p l).near u
      rw [mem_ball,dist_comm]
      rw [dist_comm u] at hn
      change dist u x ≤ A^2*Real.sqrt (s.grid.t j)+r l/10 at hu
      exact (dist_triangle _ u _).trans_lt (by unfold M; linarith only [hu,h₀,h₃,hn])
    · have he := m.active_eq W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
        s.rolling_good.2.1.1 l ((p l).label u)
      apply he.subset
      rw [active,Paint.active_iff]
      refine ⟨u,rfl,?_⟩
      rw [Rule.equation]
      exact ht'

def Few (j d : ℕ) (ρ : ℝ) : Prop :=
  ∀ x : UnitTorus × UnitTorus, ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ ρ ∧
    ∀ z ∉ E, ∀ c, c = x.1 ∨ c = x.2 → h.Quiet j d c z

theorem few {τ ρ : ℝ} (hj : j ≤ s.grid.k) (ha : h.Activation j τ) (hp : 0 ≤ τ)
    (d : ℕ) (hs : 2*(j*((2*(A^(d+2)+2)+1)^4*τ)) ≤ ρ) : h.Few j d ρ := by
  intro x
  obtain ⟨S,hS,h₁,h₂⟩ := h.quiet_ball hj ha hp d x.1
  obtain ⟨T,hT,h₃,h₄⟩ := h.quiet_ball hj ha hp d x.2
  refine ⟨S ∪ T,hS.union hT,(measureReal_union_le _ _).trans
    ((add_le_add h₁ h₃).trans (by rwa [← two_mul])),?_⟩
  rintro z hz c (rfl|rfl)
  · exact h₂ z (fun he => hz (Or.inl he))
  · exact h₄ z (fun he => hz (Or.inr he))

end Room

end Gauge
end Critical.Shield.Method.Vary
