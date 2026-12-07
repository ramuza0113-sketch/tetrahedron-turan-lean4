/-
  TetrahedronFlagCert/AlgebraicHierarchy.lean
  Pure-Kernel Lean 4 (v4.36.0) Formalization of:
    1. Cauchy-Schwarz Higher-Order Degree-Stationarity Hierarchy (Theorem 1)
    2. Iterated Bootstrap Homomorphism-Multiplicativity & Quotient Stationarity (Theorem 2)
    3. Trust-Region Hereditary Subgraph Slack Pruning for Order-(m+1) Certificates (Theorem 3)
    4. Exact Integer PSD Factor Nonnegativity & Sub-Simplex Perturbation Bounds
  Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace TetrahedronFlagCert

/-! ## Section 1: Constructive Cauchy-Schwarz Degeneracy & Higher-Order Stationarity -/

/-- Constructive integer Cauchy-Schwarz degeneracy lemma:
    If a quadratic form `p^2 * A + 2 * p * q * C + q^2 * D >= 0` holds for all integers `p, q`,
    and `A = 0`, then the cross term `C` must vanish identically (`C = 0`). -/
theorem quadratic_form_cross_zero_of_diag_zero
    (A C D : Int)
    (h_psd : ∀ p q : Int, 0 ≤ p * p * A + 2 * (p * q * C) + q * q * D)
    (hA : A = 0) :
    C = 0 := by
  have hD : 0 ≤ D := by
    have h01 := h_psd 0 1
    simp at h01
    omega
  by_cases hC_pos : 0 < C
  · have h_eval := h_psd (-(D + 1)) 1
    rw [hA] at h_eval
    simp only [Int.mul_zero, Int.zero_add, Int.mul_one] at h_eval
    have h1 : 1 ≤ C := hC_pos
    have h2 : 0 ≤ D + 1 := by omega
    have h3 : (D + 1) * 1 ≤ (D + 1) * C := Int.mul_le_mul_of_nonneg_left h1 h2
    rw [Int.mul_one] at h3
    have h4 : (-(D + 1)) * C = -((D + 1) * C) := Int.neg_mul (D + 1) C
    rw [h4] at h_eval
    omega
  · by_cases hC_neg : C < 0
    · have h_eval := h_psd (D + 1) 1
      rw [hA] at h_eval
      simp only [Int.mul_zero, Int.zero_add, Int.mul_one] at h_eval
      have h1 : 1 ≤ -C := by omega
      have h2 : 0 ≤ D + 1 := by omega
      have h3 : (D + 1) * 1 ≤ (D + 1) * (-C) := Int.mul_le_mul_of_nonneg_left h1 h2
      rw [Int.mul_one, Int.mul_neg] at h3
      omega
    · omega

/-- Abstract 1-rooted flag-algebra bilinear model at a positive homomorphism `phi0`,
    scaled to exact integers (clearing common rational denominators).
    `pair u f` represents `L * phi0([[ u * f ]]_1)`. -/
structure RootedBilinearForm (α : Type) where
  pair : α → α → Int
  add : α → α → α
  smul : Int → α → α
  pair_symm : ∀ x y : α, pair x y = pair y x
  pair_add_left : ∀ x y z : α, pair (add x y) z = pair x z + pair y z
  pair_smul_left : ∀ c : Int, ∀ x y : α, pair (smul c x) y = c * pair x y
  pair_psd : ∀ x : α, 0 ≤ pair x x

/-- Expansion of `pair (p • u + q • f) (p • u + q • f)` for any `RootedBilinearForm`. -/
theorem rooted_quadratic_nonneg {α : Type} (B : RootedBilinearForm α)
    (u f : α) (p q : Int) :
    0 ≤ p * p * B.pair u u + 2 * (p * q * B.pair u f) + q * q * B.pair f f := by
  have h0 := B.pair_psd (B.add (B.smul p u) (B.smul q f))
  have h_smul_right : ∀ (c : Int) (x y : α), B.pair x (B.smul c y) = c * B.pair x y := by
    intro c x y
    rw [B.pair_symm x (B.smul c y), B.pair_smul_left, B.pair_symm y x]
  have h_add_right : ∀ (x y z : α), B.pair x (B.add y z) = B.pair x y + B.pair x z := by
    intro x y z
    rw [B.pair_symm x (B.add y z), B.pair_add_left, B.pair_symm y x, B.pair_symm z x]
  rw [B.pair_add_left, h_add_right, h_add_right,
      B.pair_smul_left, B.pair_smul_left, B.pair_smul_left, B.pair_smul_left,
      h_smul_right, h_smul_right, h_smul_right, h_smul_right,
      B.pair_symm f u] at h0
  have ha : p * (p * B.pair u u) = p * p * B.pair u u := (Int.mul_assoc p p (B.pair u u)).symm
  have hb : p * (q * B.pair u f) = p * q * B.pair u f := (Int.mul_assoc p q (B.pair u f)).symm
  have hc : q * (p * B.pair u f) = p * q * B.pair u f := by
    rw [← Int.mul_assoc q p (B.pair u f), Int.mul_comm q p]
  have hd : q * (q * B.pair f f) = q * q * B.pair f f := (Int.mul_assoc q q (B.pair f f)).symm
  omega

/-- Theorem 1 (Cauchy-Schwarz Higher-Order Vanishing):
    Any null vector `u` (`B.pair u u = 0`, such as the degree-deviation element
    `D_rho * d - P_rho * 1_{sigma_1}` at an extremal homomorphism) is orthogonal to
    EVERY element `f` of arbitrary vertex order (`B.pair u f = 0`). -/
theorem cauchy_schwarz_null_orthogonal {α : Type} (B : RootedBilinearForm α)
    (u f : α) (hu : B.pair u u = 0) :
    B.pair u f = 0 := by
  exact quadratic_form_cross_zero_of_diag_zero
    (B.pair u u) (B.pair u f) (B.pair f f)
    (fun p q => rooted_quadratic_nonneg B u f p q)
    hu

/-- Corollary 1a (Higher-Order Degree-Stationarity Identity):
    If `u = q_den • d + (-p_num) • one` has `B.pair u u = 0`, then for every 1-rooted flag `f`
    of arbitrary order `l`, `q_den * B.pair d f = p_num * B.pair one f`. -/
theorem higher_order_degree_stationarity {α : Type} (B : RootedBilinearForm α)
    (d one f : α) (p_num q_den : Int)
    (h_var_zero : B.pair (B.add (B.smul q_den d) (B.smul (-p_num) one))
                         (B.add (B.smul q_den d) (B.smul (-p_num) one)) = 0) :
    q_den * B.pair d f = p_num * B.pair one f := by
  have horth := cauchy_schwarz_null_orthogonal B
    (B.add (B.smul q_den d) (B.smul (-p_num) one)) f h_var_zero
  rw [B.pair_add_left, B.pair_smul_left, B.pair_smul_left, Int.neg_mul] at horth
  omega

/-- Corollary 1b (Unconditional Downward-Kernel Vanishing):
    Under the hypotheses of Corollary 1a with `q_den ≠ 0`, any element `h` in the downward
    averaging kernel (`B.pair one h = 0`) satisfies `B.pair d h = 0` UNCONDITIONALLY
    (completely independent of the unknown extremal density `p_num / q_den`). -/
theorem downward_kernel_degree_vanishing {α : Type} (B : RootedBilinearForm α)
    (d one h : α) (p_num q_den : Int)
    (hq : q_den ≠ 0)
    (h_var_zero : B.pair (B.add (B.smul q_den d) (B.smul (-p_num) one))
                         (B.add (B.smul q_den d) (B.smul (-p_num) one)) = 0)
    (h_ker : B.pair one h = 0) :
    B.pair d h = 0 := by
  have hstat := higher_order_degree_stationarity B d one h p_num q_den h_var_zero
  rw [h_ker, Int.mul_zero] at hstat
  cases Int.mul_eq_zero.mp hstat with
  | inl hq0 => exact absurd hq0 hq
  | inr hdh => exact hdh


/-! ## Section 2: Iterated Bootstrap Homomorphism-Multiplicativity (Theorem 2) -/

/-- Exact rational interval variance nonnegativity:
    Whenever `B_lo <= rho <= B_hi` (written over common denominator `D > 0` as
    `P_lo <= rho_num` and `rho_num <= P_hi`), the quadratic polynomial
    `-(rho_num^2) + (P_lo + P_hi) * rho_num - P_lo * P_hi` is nonnegative. -/
theorem bootstrap_variance_nonneg
    (rho_num P_lo P_hi : Int)
    (h_lo : P_lo ≤ rho_num)
    (h_hi : rho_num ≤ P_hi) :
    0 ≤ -(rho_num * rho_num) + (P_lo + P_hi) * rho_num - P_lo * P_hi := by
  have h1 : 0 ≤ rho_num - P_lo := by omega
  have h2 : 0 ≤ P_hi - rho_num := by omega
  have hprod : 0 ≤ (rho_num - P_lo) * (P_hi - rho_num) := Int.mul_nonneg h1 h2
  have hexp : (rho_num - P_lo) * (P_hi - rho_num) =
      -(rho_num * rho_num) + (P_lo + P_hi) * rho_num - P_lo * P_hi := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hcomm : P_lo * rho_num = rho_num * P_lo := Int.mul_comm P_lo rho_num
    have hadd : (P_lo + P_hi) * rho_num = P_lo * rho_num + P_hi * rho_num :=
      Int.add_mul P_lo P_hi rho_num
    have hcomm2 : P_hi * rho_num = rho_num * P_hi := Int.mul_comm P_hi rho_num
    omega
  omega

/-- Exact bootstrap product/quotient nonnegativity:
    If `P_lo <= rho_num <= P_hi` and `phi_U >= 0`, then for a multiplicative/quotient term
    satisfying `phi_DU = rho_num * phi_U`, both `phi_DU - P_lo * phi_U >= 0` and
    `P_hi * phi_U - phi_DU >= 0`. -/
theorem bootstrap_quotient_lower_nonneg
    (rho_num P_lo phi_U phi_DU : Int)
    (h_lo : P_lo ≤ rho_num)
    (h_pos : 0 ≤ phi_U)
    (h_mult : phi_DU = rho_num * phi_U) :
    0 ≤ phi_DU - P_lo * phi_U := by
  rw [h_mult]
  have hdiff : rho_num * phi_U - P_lo * phi_U = (rho_num - P_lo) * phi_U :=
    (Int.sub_mul rho_num P_lo phi_U).symm
  rw [hdiff]
  exact Int.mul_nonneg (by omega) h_pos

theorem bootstrap_quotient_upper_nonneg
    (rho_num P_hi phi_U phi_DU : Int)
    (h_hi : rho_num ≤ P_hi)
    (h_pos : 0 ≤ phi_U)
    (h_mult : phi_DU = rho_num * phi_U) :
    0 ≤ P_hi * phi_U - phi_DU := by
  rw [h_mult]
  have hdiff : P_hi * phi_U - rho_num * phi_U = (P_hi - rho_num) * phi_U :=
    (Int.sub_mul P_hi rho_num phi_U).symm
  rw [hdiff]
  exact Int.mul_nonneg (by omega) h_pos

/-- Theorem 2 (Iterated Bootstrap Disjunction Soundness, cleared to integer denominator `L`):
    Suppose we have already proved `rho_L <= B_hi_L`. Pick any threshold `B_lo_L`.
    If whenever `B_lo_L <= rho_L <= B_hi_L`, a valid nonnegative dual penalty `boot_penalty >= 0`
    and SOS/equality shift `sos_eq >= 0` satisfy `rho_L + sos_eq + boot_penalty <= U_raw_L`,
    then UNCONDITIONALLY `rho_L <= max B_lo_L U_raw_L`. -/
theorem bootstrap_step_soundness
    (rho_L B_lo_L B_hi_L U_raw_L : Int)
    (h_prior : rho_L ≤ B_hi_L)
    (h_cert : B_lo_L ≤ rho_L → rho_L ≤ B_hi_L →
      ∃ sos_eq boot_pen : Int, 0 ≤ sos_eq ∧ 0 ≤ boot_pen ∧
        rho_L + sos_eq + boot_pen ≤ U_raw_L) :
    rho_L ≤ max B_lo_L U_raw_L := by
  by_cases h_case : B_lo_L ≤ rho_L
  · obtain ⟨sos_eq, boot_pen, hsos, hboot, hub⟩ := h_cert h_case h_prior
    have h1 : rho_L ≤ U_raw_L := by omega
    have h2 : U_raw_L ≤ max B_lo_L U_raw_L := Int.le_max_right B_lo_L U_raw_L
    omega
  · have h1 : rho_L ≤ B_lo_L := by omega
    have h2 : B_lo_L ≤ max B_lo_L U_raw_L := Int.le_max_left B_lo_L U_raw_L
    omega


/-! ## Section 3: Trust-Region Hereditary Subgraph Slack Pruning (Theorem 3) -/

/-- Sum of an integer list. -/
def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

/-- Upper bound on the sum of a list when every element is `<= U`. -/
theorem sumInt_le_length_mul :
    ∀ (xs : List Int) (U : Int),
      (∀ x ∈ xs, x ≤ U) → sumInt xs ≤ (xs.length : Int) * U
  | [], _, _ => by simp [sumInt]
  | x :: xs, U, h => by
    simp only [sumInt, List.length_cons]
    have hx : x ≤ U := h x (List.Mem.head xs)
    have hxs : sumInt xs ≤ (xs.length : Int) * U :=
      sumInt_le_length_mul xs U (fun y hy => h y (List.Mem.tail x hy))
    have hlen : ((xs.length + 1 : Nat) : Int) * U = (xs.length : Int) * U + U := by
      rw [Int.natCast_add, Int.add_mul]
      simp
    omega

/-- Strengthened sum bound when every element is `<= U` AND at least one element
    satisfies `x <= U - tau_slack` (`tau_slack >= 0`). -/
theorem sumInt_le_of_one_slack :
    ∀ (xs : List Int) (U tau_slack : Int),
      (∀ x ∈ xs, x ≤ U) →
      (∃ v ∈ xs, v ≤ U - tau_slack) →
      sumInt xs ≤ (xs.length : Int) * U - tau_slack
  | [], _, _, _, ⟨_, hmem, _⟩ => by cases hmem
  | x :: xs, U, tau_slack, hall, ⟨v, hv_mem, hv_slack⟩ => by
    simp only [sumInt, List.length_cons]
    have hlen : ((xs.length + 1 : Nat) : Int) * U = (xs.length : Int) * U + U := by
      rw [Int.natCast_add, Int.add_mul]
      simp
    cases hv_mem with
    | head =>
      have hxs : sumInt xs ≤ (xs.length : Int) * U :=
        sumInt_le_length_mul xs U (fun y hy => hall y (List.Mem.tail x hy))
      omega
    | tail _ htail =>
      have hx : x ≤ U := hall x (List.Mem.head xs)
      have hxs : sumInt xs ≤ (xs.length : Int) * U - tau_slack :=
        sumInt_le_of_one_slack xs U tau_slack
          (fun y hy => hall y (List.Mem.tail x hy))
          ⟨v, htail, hv_slack⟩
      omega

/-- Theorem 3 (Trust-Region Hereditary Subgraph Pruning for Order-(m+1) Flag Certificates):
    Let `deck` be the `(m+1)` vertex-deletion values `C_m(G - w)` of an `(m+1)`-vertex graph `G`,
    each bounded above by the verified order-`m` maximum `U_m`.
    If at least one deletion has slack `>= tau_slack` (`C_m(G - v) <= U_m - tau_slack`),
    the order-`(m+1)` perturbation satisfies `delta <= eps`, and the trust-region condition
    `(m+1) * eps + (m+1) * B_target >= (m+1) * U_m - tau_slack` (i.e. `(m+1)*(eps + U_m - B_target) <= tau_slack`)
    holds, then the scaled order-`(m+1)` value `sumInt deck + (m+1) * delta` is at most `(m+1) * B_target`! -/
theorem hereditary_pruning_soundness
    (deck : List Int) (U_m tau_slack delta eps B_target : Int)
    (h_all_le : ∀ c ∈ deck, c ≤ U_m)
    (h_non_tight : ∃ c ∈ deck, c ≤ U_m - tau_slack)
    (h_delta_ub : delta ≤ eps)
    (h_trust : (deck.length : Int) * eps - tau_slack ≤ (deck.length : Int) * (B_target - U_m)) :
    sumInt deck + (deck.length : Int) * delta ≤ (deck.length : Int) * B_target := by
  have hsum := sumInt_le_of_one_slack deck U_m tau_slack h_all_le h_non_tight
  have hlen_nonneg : 0 ≤ (deck.length : Int) := Int.natCast_nonneg deck.length
  have hdel : (deck.length : Int) * delta ≤ (deck.length : Int) * eps :=
    Int.mul_le_mul_of_nonneg_left h_delta_ub hlen_nonneg
  have hdiff : (deck.length : Int) * (B_target - U_m) =
      (deck.length : Int) * B_target - (deck.length : Int) * U_m :=
    Int.mul_sub (deck.length : Int) B_target U_m
  omega


/-! ## Section 4: Sub-Simplex Entrywise Upper Bound & Integer Sum-of-Squares PSD -/

/-- Dot product of two integer lists. -/
def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | q :: qs, a :: as_ => q * a + dotInt qs as_

/-- Uniform perturbation bound over nonnegative count vectors:
    If `a_i >= 0` for all `i`, and `q_i <= q_max` (`q_max >= 0`) for all `i`,
    then `dotInt qs as_ <= q_max * sumInt as_`. -/
theorem dotInt_le_max_mul_sum :
    ∀ (qs as_ : List Int) (q_max : Int),
      0 ≤ q_max →
      (∀ q ∈ qs, q ≤ q_max) →
      (∀ a ∈ as_, 0 ≤ a) →
      dotInt qs as_ ≤ q_max * sumInt as_
  | [], as_, q_max, hq0, _, ha_pos => by
    simp only [dotInt]
    have hsum : 0 ≤ sumInt as_ := by
      induction as_ with
      | nil => simp [sumInt]
      | cons a tl ih =>
        simp only [sumInt]
        have h1 : 0 ≤ a := ha_pos a (List.Mem.head tl)
        have h2 : 0 ≤ sumInt tl := ih (fun y hy => ha_pos y (List.Mem.tail a hy))
        omega
    exact Int.mul_nonneg hq0 hsum
  | _ :: _, [], _, _, _, _ => by
    simp [dotInt, sumInt]
  | q :: qs, a :: as_, q_max, hq0, hq_ub, ha_pos => by
    simp only [dotInt, sumInt]
    have hq1 : q ≤ q_max := hq_ub q (List.Mem.head qs)
    have ha1 : 0 ≤ a := ha_pos a (List.Mem.head as_)
    have hqa : q * a ≤ q_max * a := Int.mul_le_mul_of_nonneg_right hq1 ha1
    have hrec : dotInt qs as_ ≤ q_max * sumInt as_ :=
      dotInt_le_max_mul_sum qs as_ q_max hq0
        (fun x hx => hq_ub x (List.Mem.tail q hx))
        (fun y hy => ha_pos y (List.Mem.tail a hy))
    rw [Int.mul_add]
    omega

/-- Integer Sum-of-Squares PSD certificate:
    For any list of integer factor vectors `factors` (representing `M^2 * Q = sum_r a_r a_r^T`),
    the quadratic form `sum_r (a_r . x)^2` is nonnegative for every integer vector `x`. -/
def sosQuadraticEval (factors : List (List Int)) (x : List Int) : Int :=
  match factors with
  | [] => 0
  | row :: rest =>
    let s := dotInt row x
    s * s + sosQuadraticEval rest x

theorem sosQuadraticEval_nonneg :
    ∀ (factors : List (List Int)) (x : List Int), 0 ≤ sosQuadraticEval factors x
  | [], _ => by simp [sosQuadraticEval]
  | row :: rest, x => by
    simp only [sosQuadraticEval]
    have hsq : 0 ≤ dotInt row x * dotInt row x := by
      by_cases hs : 0 ≤ dotInt row x
      · exact Int.mul_nonneg hs hs
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hrest : 0 ≤ sosQuadraticEval rest x := sosQuadraticEval_nonneg rest x
    omega

/-- Joint Coupled Order-m / Order-(m+1) Hereditary Split Bound (Theorem 3b):
    When an `(m+1)`-element deck has every deletion bounded by `U_any` and at least one
    non-tight deletion bounded by `U_out` (equivalent to slack `tau_slack = U_any - U_out`),
    adding an order-`(m+1)` perturbation `delta_L <= eps_L` yields
    `sumInt deck + delta_L <= ((deck.length : Int) - 1) * U_any + U_out + eps_L`. -/
theorem joint_hereditary_split_soundness
    (deck : List Int) (U_any U_out delta_L eps_L : Int)
    (h_all_any : ∀ c ∈ deck, c ≤ U_any)
    (h_one_out : ∃ c ∈ deck, c ≤ U_out)
    (h_delta_ub : delta_L ≤ eps_L) :
    sumInt deck + delta_L ≤ ((deck.length : Int) - 1) * U_any + U_out + eps_L := by
  have hex : ∃ c ∈ deck, c ≤ U_any - (U_any - U_out) := by
    obtain ⟨c, hc_mem, hc_ub⟩ := h_one_out
    exact ⟨c, hc_mem, by omega⟩
  have hsum := sumInt_le_of_one_slack deck U_any (U_any - U_out) h_all_any hex
  have hexp : ((deck.length : Int) - 1) * U_any = (deck.length : Int) * U_any - U_any := by
    rw [Int.sub_mul, Int.one_mul]
  omega

/-- Elementary integer Cauchy-Schwarz off-diagonal SOS bound without square roots:
    For any two integers `a, b`, `2 * (a * b) <= a * a + b * b`. -/
theorem two_mul_le_add_sq (a b : Int) :
    2 * (a * b) ≤ a * a + b * b := by
  have hsq : 0 ≤ (a - b) * (a - b) := by
    by_cases h : 0 ≤ a - b
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hexp : (a - b) * (a - b) = a * a - a * b - b * a + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have hcomm : b * a = a * b := Int.mul_comm b a
  omega

/-- Off-diagonal entry `(i, j)` of an integer SOS Gram matrix `sum_r a_r a_r^T`. -/
def sosEntryEval (factors : List (List Int)) (i j : Nat) : Int :=
  match factors with
  | [] => 0
  | row :: rest =>
    let ai := row.getD i 0
    let aj := row.getD j 0
    ai * aj + sosEntryEval rest i j

/-- Every off-diagonal entry of an integer SOS Gram matrix satisfies
    `2 * Q_{i,j} <= Q_{i,i} + Q_{j,j}` (and hence `Q_{i,j} <= max_k Q_{k,k}`). -/
theorem sosEntryEval_two_le_diag_sum :
    ∀ (factors : List (List Int)) (i j : Nat),
      2 * sosEntryEval factors i j ≤ sosEntryEval factors i i + sosEntryEval factors j j
  | [], _, _ => by simp [sosEntryEval]
  | row :: rest, i, j => by
    simp only [sosEntryEval]
    have hhead := two_mul_le_add_sq (row.getD i 0) (row.getD j 0)
    have htail := sosEntryEval_two_le_diag_sum rest i j
    omega

end TetrahedronFlagCert
