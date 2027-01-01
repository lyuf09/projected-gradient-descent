theory Boundary_Constrained_Quadratic
  imports "Projected_Gradient_Descent.Main_Results"
begin

section \<open>A quadratic with an active boundary\<close>

definition boundary_objective :: "real \<Rightarrow> real"
  where "boundary_objective x = (x - 2) ^ 2 / 2"

definition boundary_gradient :: "real \<Rightarrow> real"
  where "boundary_gradient x = x - 2"

definition boundary_feasible :: "real set"
  where "boundary_feasible = {0..1}"

lemma boundary_closed: "closed boundary_feasible"
  by (simp add: boundary_feasible_def)

lemma boundary_convex: "convex boundary_feasible"
  by (simp add: boundary_feasible_def)

lemma boundary_mem: "(0::real) \<in> boundary_feasible" "(1::real) \<in> boundary_feasible"
  by (simp_all add: boundary_feasible_def)

lemma boundary_derivative:
  "(boundary_objective has_real_derivative boundary_gradient x) (at x)"
  unfolding boundary_objective_def boundary_gradient_def
  by (auto intro!: derivative_eq_intros simp: power2_eq_square field_simps)

lemma boundary_objective_convex: "convex_on boundary_feasible boundary_objective"
proof (rule convex_on_realI[where f' = boundary_gradient])
  show "connected boundary_feasible"
    by (rule convex_connected[OF boundary_convex])
  show "\<And>x. x \<in> boundary_feasible \<Longrightarrow>
      (boundary_objective has_real_derivative boundary_gradient x) (at x)"
    by (rule boundary_derivative)
  show "\<And>x y. x \<in> boundary_feasible \<Longrightarrow> y \<in> boundary_feasible \<Longrightarrow>
      x \<le> y \<Longrightarrow> boundary_gradient x \<le> boundary_gradient y"
    by (simp add: boundary_gradient_def)
qed

lemma boundary_has_gradient:
  "has_gradient_on boundary_objective boundary_feasible boundary_gradient"
  unfolding has_gradient_on_def
proof (intro ballI)
  fix x :: real
  assume "x \<in> boundary_feasible"
  have "(\<lambda>h. inner h (boundary_gradient x)) = (*) (boundary_gradient x)"
    by (rule ext) (simp add: inner_real_def mult.commute)
  with boundary_derivative[of x] show "has_gradient boundary_objective x (boundary_gradient x)"
    unfolding has_gradient_def has_field_derivative_def by simp
qed

text \<open>The quadratic remainder is exact, so both bound constants are 1.\<close>

lemma boundary_expansion:
  "boundary_objective y = boundary_objective x
    + inner (boundary_gradient x) (y - x) + (1 / 2) * norm (y - x) ^ 2"
  unfolding boundary_objective_def boundary_gradient_def
  by (simp add: power2_eq_square field_simps; algebra)

lemma boundary_smooth:
  "smooth_convex_on 1 boundary_feasible boundary_objective boundary_gradient"
proof (rule smooth_convex_onI)
  show "convex_differentiable_on boundary_feasible boundary_objective boundary_gradient"
    by (rule convex_differentiable_onI[OF boundary_objective_convex boundary_has_gradient])
  show "smooth_upper_bound_on 1 boundary_feasible boundary_objective boundary_gradient"
  proof (rule smooth_upper_bound_onI)
    show "0 \<le> (1 :: real)" by simp
  next
    fix x y
    assume "x \<in> boundary_feasible" "y \<in> boundary_feasible"
    show "boundary_objective y \<le> boundary_objective x
        + inner (boundary_gradient x) (y - x) + (1 / 2) * norm (y - x) ^ 2"
      by (simp only: boundary_expansion[of y x] order_refl)
  qed
qed

lemma boundary_strong:
  "strongly_smooth_convex_on 1 1 boundary_feasible boundary_objective boundary_gradient"
proof (rule strongly_smooth_convex_onI[OF boundary_smooth])
  show "strong_convex_lower_bound_on 1 boundary_feasible boundary_objective boundary_gradient"
  proof (rule strong_convex_lower_bound_onI)
    show "0 \<le> (1 :: real)" by simp
  next
    fix x y
    assume "x \<in> boundary_feasible" "y \<in> boundary_feasible"
    show "boundary_objective x + inner (boundary_gradient x) (y - x)
        + (1 / 2) * norm (y - x) ^ 2 \<le> boundary_objective y"
      by (simp only: boundary_expansion[of y x] order_refl)
  qed
qed

section \<open>Optimality at the endpoint\<close>

lemma boundary_gradient_nonzero: "boundary_gradient 1 = -1"
  by (simp add: boundary_gradient_def)

lemma boundary_first_order: "first_order_condition_at boundary_feasible (boundary_gradient 1) 1"
proof (rule first_order_condition_atI[OF boundary_mem(2)])
  fix y
  assume "y \<in> boundary_feasible"
  then show "0 \<le> inner (boundary_gradient 1) (y - 1)"
    by (simp add: boundary_feasible_def boundary_gradient_nonzero)
qed

lemma boundary_mapping_zero:
  assumes "0 < alpha"
  shows "projected_gradient_mapping boundary_feasible alpha boundary_gradient 1 = 0"
  using projected_gradient_mapping_optimality_certificate[
    OF boundary_convex boundary_closed boundary_mem(2) assms, where G = boundary_gradient]
    boundary_first_order by blast

lemma boundary_minimum: "global_min_on boundary_feasible boundary_objective 1"
proof (rule projected_gradient_mapping_global_min_certificate[
      OF boundary_smooth boundary_closed boundary_convex boundary_mem(2), where alpha = 1])
  show "0 < (1::real)" by simp
  then show "projected_gradient_mapping boundary_feasible 1 boundary_gradient 1 = 0"
    by (rule boundary_mapping_zero)
qed

lemma boundary_unique_minimum:
  assumes "global_min_on boundary_feasible boundary_objective x"
  shows "x = 1"
  by (rule strongly_smooth_convex_global_min_unique[OF boundary_strong _ assms boundary_minimum]) simp

section \<open>Rates from the public interface\<close>

primrec boundary_iterates :: "nat \<Rightarrow> real"
  where
    "boundary_iterates 0 = 0"
  | "boundary_iterates (Suc n) =
      projected_gradient_step boundary_feasible (1 / 2) boundary_gradient (boundary_iterates n)"

lemma boundary_iteration:
  "projected_gradient_descent_iterates boundary_feasible (1 / 2) boundary_gradient boundary_iterates"
  by (rule projected_gradient_descent_iteratesI) simp

lemma boundary_initial_feasible: "boundary_iterates 0 \<in> boundary_feasible"
  using boundary_mem(1) by simp

lemma boundary_step_size: "0 < (1 / 2 :: real)" "(1 / 2 :: real) * 1 \<le> 1"
  by simp_all

lemma boundary_objective_gap:
  assumes "0 < N"
  shows "boundary_objective (boundary_iterates N) - boundary_objective 1 \<le> 1 / real N"
  using projected_gradient_descent_sublinear_complexity[
    OF boundary_smooth boundary_closed boundary_convex boundary_iteration
      boundary_initial_feasible boundary_step_size boundary_minimum assms]
  by simp

lemma boundary_distance_sq:
  "norm (boundary_iterates N - 1) ^ 2 \<le> (2 / 3 :: real) ^ N"
proof -
  have "projected_gradient_linear_rate_factor (1 / 2) 1 = (2 / 3 :: real)"
    by (simp add: projected_gradient_linear_rate_factor_def inverse_eq_divide)
  with projected_gradient_descent_linear_distance_complexity[
    OF boundary_strong boundary_closed boundary_convex boundary_iteration
      boundary_initial_feasible boundary_step_size boundary_minimum, where N = N]
  show ?thesis by simp
qed

end
