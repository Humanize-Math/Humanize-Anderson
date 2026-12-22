import PaperAlignment.PowerMicroChannels

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro

open scoped ContinuousMap
local notation "Pair" => (ℕ → Ω) × (ℕ → Ω)
variable [StandardBorelSpace Ω] [Nonempty Ω]

def historyCharge (m : Method q.setup) (C D : ℝ) (j : ℕ) :=
  (1+amplification m)^j * (8*C + j*(q.setup.M*jitterRate*(2*D)))

theorem micro_history (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) {Q : ℝ} (hQ : 0 ≤ Q) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0)) {k : ℕ},
      k ≤ s.grid.k → ∀ {ρ a : ℝ}, 0 < ρ → ρ ≤ a*Real.sqrt s.startTime → ∀ y : UnitTorus,
      ∃ E : Set Pair, MeasurableSet E ∧
        (Board.insideRefresh W y ρ).real E ≤ (1+k)*Real.exp (-Q*A) ∧
        ∀ᵐ z ∂Board.insideRefresh W y ρ, z ∉ E →
          ‖s.potentialAt k (-A,x,0) z.1 - s.potentialAt k (-A,x,0) z.2‖ ≤
            historyCharge m C D k * a^2 / s.startTime := by
  obtain ⟨C,hC,h₀⟩ := normalized_sup W φ hQ
  obtain ⟨D,hD,h₁⟩ := normalized_sup W m.d.φ hQ
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [tau_lower W B,eventually_ge_atTop (8192:ℝ)] with A he ha s x h k hk ρ a hρ hr y
  letI : IsProbabilityMeasure (Board.insideRefresh W y ρ) := by unfold Board.insideRefresh;infer_instance
  have hp := s.pos
  have hτ := s.startTime_pos
  have hcut : h.data.i.ε = Real.exp (-A) := by rw [data,record_scale]; simp
  have hb : s.startTime ≤ h.data.i.ε^2 := by
    have hh := micro_sq_le (by norm_num : (0:ℝ) ≤ 2+1) (s.start 0).hb
      (record s.pos (0:State)).i
    rw [record_scale] at hh
    rw [hcut]
    exact hh
  have hi : Real.exp (-(2*A)) ≤ h.data.i.ε :=
    (he s).trans (Real.sqrt_le_iff.mpr ⟨h.data.i.positive.le,hb⟩)
  have hl : h.data.i.ε ≤ 1 := hcut.trans_le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp.le))
  obtain ⟨F,hF,hprice,hfirst⟩ := h₀ ha hi hl hτ hb hρ hr y 0
  have hu (i : Fin k) : s.startTime ≤ s.grid.t (i.val+1) :=
    s.grid.start.symm.le.trans (s.grid.increasing (Nat.zero_le _) (i.isLt.trans_le hk))
  have hs (i : Fin k) := h₁ ha ((he s).trans (Real.sqrt_le_sqrt (hu i)))
    (Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ (i.isLt.trans_le hk)).trans_eq (one_pow _).symm⟩)
    hτ ((hu i).trans_eq (Real.sq_sqrt (s.grid.pos _).le).symm) hρ hr y (i.val+1)
  choose E hE hc haux using hs
  refine ⟨F ∪ ⋃ i, E i,hF.union (MeasurableSet.iUnion hE),?_,?_⟩
  · have hh := (measureReal_iUnion_fintype_le E).trans (Finset.sum_le_sum (fun i _ => hc i))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    rw [add_mul,one_mul]
    exact (measureReal_union_le _ _).trans (add_le_add hprice hh)
  filter_upwards [hfirst,ae_all_iff.mpr haux] with z hz ht hf
  have hinit := h.weighted_first z.1 z.2 (by positivity : 0 ≤ C*a^2/s.startTime)
    (hz (fun h => hf (.inl h)))
  refine (tape_history h z.1 z.2 hk (by positivity : 0 ≤ 2*(D*a^2/s.startTime))
    hinit ?_).trans_eq ?_
  · intro i hi x
    have hh := ht ⟨i,hi⟩ (fun h => hf (.inr (mem_iUnion.mpr ⟨⟨i,hi⟩,h⟩))) x
    rw [Method.input,Method.input,aux_apply,aux_apply]
    exact weighted_aux ha (by positivity : 0 ≤ D*a^2/s.startTime) (s.grid.pos _) hh
  unfold historyCharge
  ring

end Critical.Shield.Method.Vary.Gauge.Room
end
